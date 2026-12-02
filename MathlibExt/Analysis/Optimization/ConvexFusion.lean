/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Sign.Defs
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Quadratic clustering with pairwise fusion

For real observations $y_i$ indexed by a finite set $I$, the scalar fusion criterion is

$$F_\lambda(x)=\tfrac12\sum_i a_i(x_i-y_i)^2
  +\tfrac\lambda2\sum_{i,j}w_{ij}|x_i-x_j|.$$

The two orientations of an edge have effective weight $(w_{ij}+w_{ji})/2$. When all
$a_i>0$, $w_{ij}\ge0$ and $\lambda\ge0$, the fit is unique. A fitted cluster balances its
weighted residuals against the pull of its neighbors. Once all points fuse, their common value
is the precision-weighted mean.

## References

* T. D. Hocking, A. Joulin, F. Bach and J.-P. Vert, [“Clusterpath: An Algorithm for Clustering
  using Convex Fusion Penalties”](https://icml.cc/2011/papers/419_icmlpaper.pdf), ICML (2011),
  §1.1, equations (2) and (4), and §2.1 for the scalar absolute-difference criterion. The proof
  of Lemma 1 in §2.2 gives the cluster balance with unit precisions. Theorem 1 there concerns
  absence of splits along the unit-weight path; `order_preserved` proves the fixed-parameter
  order inequality directly by swapping two coordinates.
* E. C. Chi and K. Lange, “Splitting Methods for Convex Clustering”,
  <https://doi.org/10.1080/10618600.2014.948181>,
  *Journal of Computational and Graphical Statistics* 24 (2015), 994–1013, equation (1.1)
  and Proposition 2.2. Their connected-graph result gives eventual fusion at the ordinary mean
  for unit precisions. `completeFusion_of_bound` and `eventually_completeFusion` instead give
  a sufficient star bound for positive, possibly unequal precisions and the weighted mean.
-/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.ConvexFusion

open Finset Set

noncomputable section

open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-- For a finite index set $I$, real fits $x_i$ and weights $w_{ij}\ge0$, the fusion penalty is
$P_w(x)=\tfrac12\sum_{i,j\in I}w_{ij}|x_i-x_j|$. The diagonal vanishes; each unordered pair
has weight $(w_{ij}+w_{ji})/2$, equal to $w_{ij}$ when the weights are symmetric. -/
def fusionPenalty (w : ι → ι → ℝ≥0) (x : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, (w i j : ℝ) * |x i - x j|) / 2

/-- For real $a_i,y_i,x_i$ on a finite set $I$, pair weights $w_{ij}\ge0$ and $\lambda\ge0$,

$$F_\lambda(x)=\tfrac12\sum_{i\in I}a_i(x_i-y_i)^2
  +\tfrac\lambda2\sum_{i,j\in I}w_{ij}|x_i-x_j|.$$

The definition does not require $a_i>0$ or $w_{ij}=w_{ji}$. Positivity of the fidelity weights
is a hypothesis of the strict-convexity and uniqueness results.

Source: T. D. Hocking, A. Joulin, F. Bach and J.-P. Vert, “Clusterpath: An Algorithm for
Clustering using Convex Fusion Penalties”, §1.1, equations (2) and (4), and §2.1
(<https://icml.cc/2011/papers/419_icmlpaper.pdf>). The scalar formula here allows nonunit
fidelity weights and averages the two orientations of each edge. -/
def quadraticObjective (a y : ι → ℝ) (w : ι → ι → ℝ≥0) (lam : ℝ≥0) (x : ι → ℝ) : ℝ :=
  (∑ i, a i * (x i - y i) ^ 2) / 2 + lam * fusionPenalty w x

private theorem fusionPenalty_nonneg (w : ι → ι → ℝ≥0) (x : ι → ℝ) : 0 ≤ fusionPenalty w x := by
  unfold fusionPenalty
  positivity

/-- For any finite index set $I$ and $w_{ij}\ge0$, the penalty
$P(x)=\tfrac12\sum_{i,j}w_{ij}|x_i-x_j|$ is convex on $\mathbb R^I$: for all $x,z$ and
$0\le t\le1$, $P((1-t)x+tz)\le(1-t)P(x)+tP(z)$. Symmetry is not required. -/
theorem convexOn_fusionPenalty (w : ι → ι → ℝ≥0) :
    ConvexOn ℝ Set.univ (fusionPenalty w) := by
  refine ⟨convex_univ, fun x _ z _ s t hs ht _ => ?_⟩
  simp only [fusionPenalty, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h (i j : ι) : (w i j : ℝ) * |s * x i + t * z i - (s * x j + t * z j)| ≤
      s * ((w i j : ℝ) * |x i - x j|) + t * ((w i j : ℝ) * |z i - z j|) := by
    rw [show s * x i + t * z i - (s * x j + t * z j) =
      s * (x i - x j) + t * (z i - z j) by ring]
    have hh := abs_add_le (s * (x i - x j)) (t * (z i - z j))
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (w i j).coe_nonneg]
  have hh := sum_le_sum (s := Finset.univ) (fun i _ =>
    sum_le_sum (s := Finset.univ) (fun j _ => h i j))
  simp only [sum_add_distrib, ← mul_sum] at hh
  linarith only [hh]

/-- If $I$ is finite and $f:\mathbb R^I\to\mathbb R$ is strictly convex on all of $\mathbb R^I$,
then for $w_{ij}\ge0$ and $\lambda\ge0$ the function
$G(x)=f(x)+\tfrac\lambda2\sum_{i,j}w_{ij}|x_i-x_j|$ is strictly convex there:
$G((1-t)x+tz)<(1-t)G(x)+tG(z)$ when $x\ne z$ and $0<t<1$. -/
theorem strictConvexOn_add_fusion {f : (ι → ℝ) → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (w : ι → ι → ℝ≥0) (lam : ℝ≥0) :
    StrictConvexOn ℝ Set.univ (fun x => f x + lam * fusionPenalty w x) :=
  hf.add_convexOn ((convexOn_fusionPenalty w).smul lam.coe_nonneg)

/-- For finite $I$, arbitrary real observations $y_i$, $a_i>0$ for every $i$, $w_{ij}\ge0$
and $\lambda\ge0$, the quadratic fusion objective $F_\lambda$ (`quadraticObjective`) satisfies
$F_\lambda((1-t)x+tz)<(1-t)F_\lambda(x)+tF_\lambda(z)$ for $x\ne z$ in $\mathbb R^I$ and
$0<t<1$. No edge needs to have positive weight. -/
theorem strictConvexOn_quadraticObjective (a y : ι → ℝ) (ha : ∀ i, 0 < a i)
    (w : ι → ι → ℝ≥0) (lam : ℝ≥0) : StrictConvexOn ℝ Set.univ (quadraticObjective a y w lam) := by
  apply strictConvexOn_add_fusion (f := fun x => (∑ i, a i * (x i - y i) ^ 2) / 2)
  refine ⟨convex_univ, fun x _ z _ hxz s t hs ht hst => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ z k := not_forall.mp (fun h => hxz (funext h))
  have gap (i : ι) : s * (a i * (x i - y i) ^ 2) + t * (a i * (z i - y i) ^ 2) -
      a i * (s * x i + t * z i - y i) ^ 2 = a i * s * t * (x i - z i) ^ 2 := by
    rw [show s = 1 - t by linarith]; ring
  have h := sum_lt_sum (s := Finset.univ) (fun i _ => sub_nonneg.mp <| (gap i) ▸
    mul_nonneg (mul_nonneg (mul_nonneg (ha i).le hs.le) ht.le) (sq_nonneg _))
    ⟨k, mem_univ k, sub_pos.mp <| (gap k) ▸
      mul_pos (mul_pos (mul_pos (ha k) hs) ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
  simp only [sum_add_distrib, ← mul_sum] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [h]

private theorem mem_box_of_le (a y : ι → ℝ) (ha : ∀ i, 0 < a i)
    (w : ι → ι → ℝ≥0) (lam : ℝ≥0) {x : ι → ℝ} {c : ℝ}
    (hx : quadraticObjective a y w lam x ≤ c) :
    x ∈ Set.univ.pi (fun i => Set.Icc (y i - √(2 * c / a i)) (y i + √(2 * c / a i))) := by
  refine Set.mem_univ_pi.mpr fun i => ?_
  have hs := single_le_sum (f := fun j => a j * (x j - y j) ^ 2)
    (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (mem_univ i)
  have hp := mul_nonneg lam.coe_nonneg (fusionPenalty_nonneg w x)
  unfold quadraticObjective at hx
  have hsq : (x i - y i) ^ 2 ≤ 2 * c / a i := (le_div_iff₀ (ha i)).mpr (by linarith)
  have hu := Real.le_sqrt_of_sq_le hsq
  have hl := Real.le_sqrt_of_sq_le (x := -(x i - y i)) (by simpa only [neg_sq] using hsq)
  exact ⟨by linarith, by linarith⟩

/-- For finite $I$, real data $y_i$, $a_i>0$ for every $i$, $w_{ij}\ge0$ and $\lambda\ge0$,
there is exactly one $x\in\mathbb R^I$ such that $F_\lambda(x)\le F_\lambda(z)$ for every
$z\in\mathbb R^I$, where $F_\lambda$ is `quadraticObjective`. This is global minimization
without a constraint on the fitted values. -/
theorem existsUnique_quadraticFit (a y : ι → ℝ) (ha : ∀ i, 0 < a i)
    (w : ι → ι → ℝ≥0) (lam : ℝ≥0) : ∃! x, IsMinOn (quadraticObjective a y w lam) Set.univ x := by
  let F := quadraticObjective a y w lam
  let K := Set.univ.pi (fun i => Set.Icc (y i - √(2 * F y / a i)) (y i + √(2 * F y / a i)))
  have bound {x} (hx : F x ≤ F y) : x ∈ K := mem_box_of_le a y ha w lam hx
  have hc : Continuous F := by unfold F quadraticObjective fusionPenalty; fun_prop
  obtain ⟨x, _, hx⟩ := (isCompact_univ_pi (fun i => isCompact_Icc) : IsCompact K).exists_isMinOn
    ⟨y, bound le_rfl⟩ hc.continuousOn
  have hmin : IsMinOn F Set.univ x := isMinOn_univ_iff.mpr fun z => by
    rcases le_total (F z) (F y) with hz | hz
    · exact hx (bound hz)
    · exact (hx (bound le_rfl)).trans hz
  exact ⟨x, hmin, fun z hz => (strictConvexOn_quadraticObjective a y ha w lam).eq_of_isMinOn
    hz hmin (Set.mem_univ z) (Set.mem_univ x)⟩

/-- For finite $I$, real $x_i,y_i$, $a_i>0$ for every $i$ and any $w_{ij}\ge0$, setting
$\lambda=0$ leaves $F_0(z)=\tfrac12\sum_i a_i(z_i-y_i)^2$. Thus $F_0(x)\le F_0(z)$ for
every $z\in\mathbb R^I$ if and only if $x_i=y_i$ for every $i$. -/
theorem quadraticFit_zero_iff (a y : ι → ℝ) (ha : ∀ i, 0 < a i) (w : ι → ι → ℝ≥0)
    (x : ι → ℝ) : IsMinOn (quadraticObjective a y w 0) Set.univ x ↔ x = y := by
  have h : IsMinOn (quadraticObjective a y w 0) Set.univ y := by
    apply isMinOn_univ_iff.mpr
    intro z
    simp only [quadraticObjective, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sum_const_zero, zero_div, NNReal.coe_zero, zero_mul, add_zero]
    exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)) (by norm_num)
  exact ⟨fun hx => (strictConvexOn_quadraticObjective a y ha w 0).eq_of_isMinOn hx h
    (Set.mem_univ _) (Set.mem_univ _), fun e => e ▸ h⟩

private theorem lineDeriv (b d : ℝ) : HasDerivAt (fun t : ℝ => b + t * d) d 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add b

private theorem pairDeriv (u v s t : ℝ) (h : u = v → s = t) :
    HasDerivAt (fun r : ℝ => |(u + r * s) - (v + r * t)|)
      ((SignType.sign (u - v) : ℝ) * (s - t)) 0 := by
  by_cases huv : u = v
  · rw [huv, h huv]
    simp [hasDerivAt_const]
  · have hh := (lineDeriv u s).sub (lineDeriv v t)
    have hn : u + 0 * s - (v + 0 * t) ≠ 0 := by simpa using sub_ne_zero.mpr huv
    simpa [Function.comp_def, Pi.sub_apply] using (hasDerivAt_abs hn).comp 0 hh

/-- Let $I$ be finite, $a_i,y_i\in\mathbb R$, $w_{ij}\ge0$ and $\lambda\ge0$. Suppose $x$
globally minimizes `quadraticObjective` and $d\in\mathbb R^I$ satisfies $d_i=d_j$ whenever
$x_i=x_j$. Moving the fitted values in direction $d$ gives the balance equation

$$\sum_i a_i(x_i-y_i)d_i
  +\tfrac\lambda2\sum_{i,j}w_{ij}\operatorname{sign}(x_i-x_j)(d_i-d_j)=0.$$

Positivity of the $a_i$ is not assumed: the hypothesis is that a minimizer is given. -/
theorem clusterBalance (a y : ι → ℝ) (w : ι → ι → ℝ≥0) (lam : ℝ≥0) {x : ι → ℝ}
    (hx : IsMinOn (quadraticObjective a y w lam) Set.univ x) (d : ι → ℝ)
    (hd : ∀ i j, x i = x j → d i = d j) :
    (∑ i, a i * (x i - y i) * d i) + lam * ((∑ i, ∑ j,
      (w i j : ℝ) * ((SignType.sign (x i - x j) : ℝ) * (d i - d j))) / 2) = 0 := by
  let F := fun t : ℝ => quadraticObjective a y w lam (fun i => x i + t * d i)
  have hm : IsLocalMin F 0 := Filter.Eventually.of_forall fun t => by
    simpa [F] using isMinOn_univ_iff.mp hx (fun i => x i + t * d i)
  have hq (i : ι) := (lineDeriv (x i) (d i)).sub_const (y i)
  have hq' (i : ι) : HasDerivAt (fun t : ℝ => a i * (x i + t * d i - y i) ^ 2)
      (2 * (a i * (x i - y i) * d i)) 0 := by
    convert ((hq i).mul (hq i)).const_mul (a i) using 1 <;> simp [sq]
    ring
  have h₁ := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hq' i)).mul_const (2 : ℝ)⁻¹
  have h₂ := ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) (fun j _ => (pairDeriv _ _ _ _ (hd i j)).const_mul (w i j : ℝ)))).mul_const
      (2 : ℝ)⁻¹).const_mul (lam : ℝ)
  apply hm.hasDerivAt_eq_zero
  have half (b : ℝ) : 2 * b * 2⁻¹ = b := by ring
  simpa [F, quadraticObjective, fusionPenalty, div_eq_mul_inv, Pi.add_def, ← mul_sum, half] using
    h₁.add h₂

/-- Let $x$ globally minimize `quadraticObjective` on $\mathbb R^I$ for finite $I$, real
observations $y_i$, $a_i>0$, $w_{ij}\ge0$ and $\lambda\ge0$. For $k\in I$, set
$C=\{i:x_i=x_k\}$ and let $d_i$ be $1$ on $C$ and $0$ elsewhere. The common fitted value is

$$x_k=\frac{\sum_{i\in C}a_i y_i
  -(\lambda/2)\sum_{i,j}w_{ij}\operatorname{sign}(x_i-x_j)(d_i-d_j)}{\sum_{i\in C}a_i}.$$

Only pairs crossing the cluster boundary contribute to the correction. The denominator is
positive because $k\in C$. -/
theorem clusterMean_eq (a y : ι → ℝ) (ha : ∀ i, 0 < a i) (w : ι → ι → ℝ≥0)
    (lam : ℝ≥0) {x : ι → ℝ} (hx : IsMinOn (quadraticObjective a y w lam) Set.univ x)
    (k : ι) :
    let C := Finset.univ.filter fun i => x i = x k
    let d := fun i => if x i = x k then (1 : ℝ) else 0
    x k = ((∑ i ∈ C, a i * y i) - lam * ((∑ i, ∑ j,
      (w i j : ℝ) * ((SignType.sign (x i - x j) : ℝ) * (d i - d j))) / 2)) / ∑ i ∈ C, a i := by
  intro C d
  have hd (i j : ι) (h : x i = x j) : d i = d j := by simp only [d, h]
  have hm := clusterBalance a y w lam hx d hd
  have hs : ∑ i, a i * (x i - y i) * d i = (∑ i ∈ C, a i) * x k - ∑ i ∈ C, a i * y i := by
    calc ∑ i, a i * (x i - y i) * d i = ∑ i ∈ C, a i * (x k - y i) := by
           rw [sum_filter]; refine sum_congr rfl fun i _ => ?_
           by_cases h : x i = x k <;> simp [d, h]
         _ = _ := by simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [hs] at hm
  have hC : C.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  apply (eq_div_iff (sum_pos (fun i _ => ha i) hC).ne').mpr
  linarith only [hm]

/-- For finite $I$, real coefficients $a_i$ and observations $y_i$, $w_{ij}\ge0$ and
$\lambda\ge0$, any global minimizer $x$ of `quadraticObjective` satisfies
$\sum_i a_i x_i=\sum_i a_i y_i$. The identity needs neither positive $a_i$ nor division by
their sum: translating every $x_i$ by the same amount leaves all pair differences unchanged. -/
theorem weightedSum_eq (a y : ι → ℝ) (w : ι → ι → ℝ≥0) (lam : ℝ≥0) {x : ι → ℝ}
    (hx : IsMinOn (quadraticObjective a y w lam) Set.univ x) :
    ∑ i, a i * x i = ∑ i, a i * y i := by
  have h := clusterBalance a y w lam hx (fun _ => 1) (fun _ _ _ => rfl)
  simpa [mul_sub, sum_sub_distrib, sub_eq_zero] using h

/-- For finite $I$ and real $y_i$, take unit fidelity weights $a_i=1$, arbitrary $w_{ij}\ge0$
and $\lambda\ge0$. Every global minimizer $x$ of `quadraticObjective` preserves the unweighted
sum: $\sum_i x_i=\sum_i y_i$. No nonemptiness assumption is needed for this sum identity. -/
theorem sum_eq (y : ι → ℝ) (w : ι → ι → ℝ≥0) (lam : ℝ≥0) {x : ι → ℝ}
    (hx : IsMinOn (quadraticObjective (fun _ => 1) y w lam) Set.univ x) : ∑ i, x i = ∑ i, y i := by
  simpa using weightedSum_eq (fun _ => 1) y w lam hx

private theorem star_bound (w : ι → ι → ℝ≥0) (lam : ℝ≥0) (b x : ι → ℝ) (k : ι)
    (hk : ∀ i, i ≠ k → |b i| ≤ (lam : ℝ) * w i k / 2) :
    -(∑ i, b i * (x i - x k)) ≤ lam * fusionPenalty w x := by
  have hh (i : ι) : -(b i * (x i - x k)) ≤
      (lam : ℝ) * (∑ j, (w i j : ℝ) * |x i - x j|) / 2 := by
    have hrow := single_le_sum (f := fun j => (w i j : ℝ) * |x i - x j|)
      (fun j _ => mul_nonneg (w i j).coe_nonneg (abs_nonneg _)) (mem_univ k)
    by_cases he : i = k
    · subst i
      simp only [sub_self, abs_zero, mul_zero, neg_zero] at hrow ⊢
      exact div_nonneg (mul_nonneg lam.coe_nonneg hrow) (by norm_num)
    · have hb := mul_le_mul_of_nonneg_right (hk i he) (abs_nonneg (x i - x k))
      have hab := neg_le_abs (b i * (x i - x k))
      rw [abs_mul] at hab
      linarith only [hab, hb, mul_le_mul_of_nonneg_left hrow lam.coe_nonneg]
  have hsum := sum_le_sum (s := Finset.univ) fun i _ => hh i
  simpa only [fusionPenalty, sum_neg_distrib, ← sum_div, ← mul_sum, mul_div_assoc] using hsum

/-- Let $I$ be finite, $a_i>0$, $y_i\in\mathbb R$, $w_{ij}\ge0$ and $\lambda\ge0$. Fix a
center $k\in I$ and $c\in\mathbb R$ with $c\sum_i a_i=\sum_i a_i y_i$. If
$|a_i(c-y_i)|\le\lambda w_{ik}/2$ for every $i\ne k$, then a vector $x$ globally minimizes
`quadraticObjective` if and only if $x_i=c$ for every $i$. The sufficient bound uses the
weights directed from $i$ to $k$; it does not require symmetry or constrain the other edges
beyond nonnegativity.

Source: E. C. Chi and K. Lange, “Splitting Methods for Convex Clustering”, Proposition 2.2
(<https://doi.org/10.1080/10618600.2014.948181>), gives the related connected-graph fusion
result with unit precisions. The displayed one-center bound is a sufficient condition derived
here, not the threshold stated in that proposition. -/
theorem completeFusion_of_bound (a y : ι → ℝ) (ha : ∀ i, 0 < a i) (w : ι → ι → ℝ≥0)
    (lam : ℝ≥0) (k : ι) (c : ℝ) (hc : c * (∑ i, a i) = ∑ i, a i * y i)
    (hk : ∀ i, i ≠ k → |a i * (c - y i)| ≤ (lam : ℝ) * w i k / 2) (x : ι → ℝ) :
    IsMinOn (quadraticObjective a y w lam) Set.univ x ↔ x = fun _ => c := by
  have hzero : ∑ i, a i * (c - y i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]; linarith
  have hm : IsMinOn (quadraticObjective a y w lam) Set.univ (fun _ => c) := by
    apply isMinOn_univ_iff.mpr
    intro z
    have hshift : ∑ i, a i * (c - y i) * (z i - z k) = ∑ i, a i * (c - y i) * (z i - c) := by
      simp only [mul_sub (a _ * _) _ _, sum_sub_distrib, ← sum_mul, hzero, zero_mul]
    have h := star_bound w lam (fun i => a i * (c - y i)) z k hk
    rw [hshift] at h
    have hsq (i : ι) : a i * (c - y i) ^ 2 + 2 * (a i * (c - y i) * (z i - c)) ≤
        a i * (z i - y i) ^ 2 := by nlinarith only [mul_nonneg (ha i).le (sq_nonneg (z i - c))]
    have hs := sum_le_sum (s := Finset.univ) fun i _ => hsq i
    simp only [sum_add_distrib, ← mul_sum] at hs
    simp only [quadraticObjective, fusionPenalty, sub_self, abs_zero, mul_zero, sum_const_zero,
      zero_div, add_zero] at h ⊢
    linarith only [h, hs]
  exact ⟨fun hx => (strictConvexOn_quadraticObjective a y ha w lam).eq_of_isMinOn hx hm
    (Set.mem_univ _) (Set.mem_univ _), fun e => e ▸ hm⟩

/-- Let $I$ be finite, $a_i>0$, $y_i\in\mathbb R$ and $w_{ij}\ge0$. If there is a center
$k\in I$ with $w_{ik}>0$ for every $i\ne k$, there exists $L\ge0$ such that for every
$\lambda\ge L$ and every $x\in\mathbb R^I$, $x$ globally minimizes `quadraticObjective` if
and only if $x_i=(\sum_j a_j y_j)/(\sum_j a_j)$ for every $i$. The star hypothesis suffices;
no positive lower bound is required for edges not directed into $k$.

Source: E. C. Chi and K. Lange, “Splitting Methods for Convex Clustering”, Proposition 2.2
(<https://doi.org/10.1080/10618600.2014.948181>), proves eventual fusion for connected graphs
with unit fidelity weights. Here the positive star suffices even with unequal precisions. -/
theorem eventually_completeFusion (a y : ι → ℝ) (ha : ∀ i, 0 < a i) (w : ι → ι → ℝ≥0)
    (k : ι) (hw : ∀ i, i ≠ k → 0 < w i k) : ∃ L : ℝ≥0, ∀ lam ≥ L, ∀ x : ι → ℝ,
    IsMinOn (quadraticObjective a y w lam) Set.univ x ↔
      x = fun _ => (∑ i, a i * y i) / ∑ i, a i := by
  let c := (∑ i, a i * y i) / ∑ i, a i
  let g := fun i => 2 * |a i * (c - y i)| / (w i k : ℝ)
  have hg (i : ι) : 0 ≤ g i := div_nonneg (by positivity) (w i k).coe_nonneg
  refine ⟨Real.toNNReal (∑ i, g i), fun lam hL x =>
    completeFusion_of_bound a y ha w lam k c ?_ ?_ x⟩
  · exact div_mul_cancel₀ _ (sum_pos (fun i _ => ha i) ⟨k, mem_univ k⟩).ne'
  · intro i hik
    have h : (∑ i, g i) ≤ (lam : ℝ) := by
      simpa only [Real.coe_toNNReal _ (sum_nonneg fun i _ => hg i)] using
        (show ((Real.toNNReal (∑ i, g i) : ℝ≥0) : ℝ) ≤ lam from hL)
    have hi := (single_le_sum (fun j _ => hg j) (mem_univ i)).trans h
    have key := (div_le_iff₀ (show (0 : ℝ) < w i k from hw i hik)).mp hi
    linarith only [key]

private theorem uniformPenalty_perm (x : ι → ℝ) (e : Equiv.Perm ι) :
    fusionPenalty (fun _ _ => 1) (x ∘ e) = fusionPenalty (fun _ _ => 1) x := by
  simp only [fusionPenalty, Function.comp_apply, NNReal.coe_one, one_mul]
  congr 1
  calc ∑ i, ∑ j, |x (e i) - x (e j)| = ∑ i, ∑ j, |x (e i) - x j| := by
         exact sum_congr rfl (fun i _ => Equiv.sum_comp e (fun j => |x (e i) - x j|))
       _ = _ := Equiv.sum_comp e (fun i => ∑ j, |x i - x j|)

/-- For real observations $y_i$ on a finite set $I$, fix $\lambda\ge0$, unit precisions
$a_i=1$ and unit pair weights $w_{ij}=1$. If $x$ globally minimizes `quadraticObjective`, then
$y_i\le y_j$ implies $x_i\le x_j$ for any $i,j\in I$. In particular $y_i=y_j$ forces
$x_i=x_j$; strict order need not be preserved because distinct observations can fuse.

Source: J. Chiquet, P. Gutierrez and G. Rigaill, “Fast Tree Inference With Weighted Fusion
Penalties”, *Journal of Computational and Graphical Statistics* 26 (2017), 205–216,
<https://doi.org/10.1080/10618600.2015.1096789>; [author version](https://arxiv.org/abs/1407.5915),
Appendix A.2.1, Lemma 2 (order preservation and absence of splits). -/
theorem order_preserved (y : ι → ℝ) (lam : ℝ≥0) {x : ι → ℝ}
    (hx : IsMinOn (quadraticObjective (fun _ => 1) y (fun _ _ => 1) lam) Set.univ x)
    {i j : ι} (hij : y i ≤ y j) : x i ≤ x j := by
  classical
  by_contra! hinv
  have hne : i ≠ j := fun e => lt_irrefl _ (e ▸ hinv)
  let e := Equiv.swap i j
  let z := x ∘ e
  have dz (k : ι) : (z k - y k) ^ 2 - (x k - y k) ^ 2 =
      (if k = i then (x j - y i) ^ 2 - (x i - y i) ^ 2 else 0) +
      (if k = j then (x i - y j) ^ 2 - (x j - y j) ^ 2 else 0) := by
    by_cases hi : k = i
    · subst k; simp [z, e, hne]
    by_cases hj : k = j
    · subst k; simp [z, e, hne.symm]
    simp [z, e, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  have hsum := sum_congr (s₁ := Finset.univ) rfl (fun k _ => dz k)
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  let F := quadraticObjective (fun _ => 1) y (fun _ _ => 1) lam
  have hzx : F z ≤ F x := by
    simp only [F, quadraticObjective, one_mul, z, uniformPenalty_perm]
    change (∑ k, (z k - y k) ^ 2) / 2 + _ ≤ _
    nlinarith only [hsum, mul_nonneg (sub_nonneg.mpr hij) (sub_nonneg.mpr hinv.le)]
  have hz : IsMinOn F Set.univ z := isMinOn_univ_iff.mpr fun u =>
    hzx.trans (isMinOn_univ_iff.mp hx u)
  have he := (strictConvexOn_quadraticObjective _ y (fun _ => zero_lt_one) _ lam).eq_of_isMinOn
    hz hx (Set.mem_univ _) (Set.mem_univ _)
  exact hinv.ne (by simpa [z, e] using congrFun he i)

end

end MathlibExt.Analysis.Optimization.ConvexFusion

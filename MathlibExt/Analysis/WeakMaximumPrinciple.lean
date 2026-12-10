/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NondivergenceFormElliptic
public import Mathlib.Topology.Order.Compact

import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Weak maximum principle for nondivergence-form uniformly elliptic operators

Let `U` be a nonempty bounded open subset of `ℝⁿ` with `n > 0`, and let
`Lu = -∑ᵢⱼ aⁱʲ u_{xᵢxⱼ} + ∑ᵢ bⁱ u_{xᵢ} + c u` be uniformly elliptic on `U` with bounded
first-order coefficients. A classical subsolution `u ∈ C²(U) ∩ C(closure U)` of `Lu ≤ 0`
attains its maximum on the boundary when `c ≡ 0`, and is bounded by the boundary maximum of
`u⁺ = max(u, 0)` when `c ≥ 0`.

The proof follows Evans. For `ε > 0`, the function `u + ε exp(λ x₀)` with `λ` large is a
strict subsolution of the operator without its zeroth-order term, so it has no interior
maximum: there its gradient vanishes and its Hessian, weighted by the positive semidefinite
matrix `(aⁱʲ)`, is nonpositive. Letting `ε → 0` gives the case `c ≡ 0`. For `c ≥ 0`, the same
argument applies on the open set where `u > 0`.

## Main results

* `weak_maximum_principle`: weak maximum principle for `c ≡ 0` and for `c ≥ 0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Section 6.4.1,
  Theorems 1 and 2, pp. 344–346, https://doi.org/10.1090/gsm/019.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 3.1, Theorem 3.1 and Corollary 3.2, pp. 32–33,
  https://doi.org/10.1007/978-3-642-61798-0.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NondivergenceFormElliptic (IsUniformlyElliptic)
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

namespace MathlibExt.Analysis.WeakMaximumPrincipleWanted

private theorem weighted_hessian_nonpos {n : ℕ} {f : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (∑ i, ∑ j, A i j *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ≤ 0 := by
  classical
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have hsum (w : E n) : ∑ i, w i • EuclideanSpace.single i 1 = w := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  have hquad (w : E n) :
      (∑ i, ∑ j, w i * w j *
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
      iteratedFDeriv ℝ 2 f x ![w, w] := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = (fderiv ℝ (fderiv ℝ f) x)
          (∑ i, w i • EuclideanSpace.single i 1)
          (∑ j, w j • EuclideanSpace.single j 1) := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
          mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hsum]
  have heq : (∑ i, ∑ j, A i j *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
      ∑ k, iteratedFDeriv ℝ 2 f x ![WithLp.toLp 2 (v k), WithLp.toLp 2 (v k)] := by
    rw [hv]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, Finset.sum_mul]
    calc
      _ = ∑ i, ∑ k, ∑ j, v k i * v k j *
          iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ k, ∑ i, ∑ j, v k i * v k j *
          iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        exact hquad (WithLp.toLp 2 (v k))
  rw [heq]
  exact Finset.sum_nonpos fun k _ =>
    iteratedFDeriv_two_nonpos_of_isLocalMax hf hmax (WithLp.toLp 2 (v k))

private theorem partialDeriv_partialDeriv_eq {n : ℕ} {f : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x _ = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

private theorem barrier_hasFDerivAt {n : ℕ} (ℓ : E n →L[ℝ] ℝ) (x : E n) :
    HasFDerivAt (fun y => Real.exp (ℓ y)) (Real.exp (ℓ x) • ℓ) x :=
  ℓ.hasFDerivAt.exp

private theorem barrier_iteratedFDeriv_two {n : ℕ} (ℓ : E n →L[ℝ] ℝ) (x v w : E n) :
    iteratedFDeriv ℝ 2 (fun y => Real.exp (ℓ y)) x ![v, w] =
      Real.exp (ℓ x) * ℓ v * ℓ w := by
  have h1 : fderiv ℝ (fun y => Real.exp (ℓ y)) = fun y => Real.exp (ℓ y) • ℓ :=
    funext fun y => (barrier_hasFDerivAt ℓ y).fderiv
  have h2 : HasFDerivAt (fun y => Real.exp (ℓ y) • ℓ)
      ((Real.exp (ℓ x) • ℓ).smulRight ℓ) x :=
    (barrier_hasFDerivAt ℓ x).smul_const ℓ
  rw [iteratedFDeriv_two_apply, h1, h2.fderiv]
  simp [mul_assoc]

/-- A classical subsolution of a uniformly elliptic operator without zeroth-order term is
bounded on `closure V` by any bound for it on `frontier V`. -/
private theorem le_of_frontier_le {n : ℕ} (hn : 0 < n) {V : Set (E n)} (hV : IsOpen V)
    (hVb : Bornology.IsBounded V)
    (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) {θ Mb : ℝ} (hθ : 0 < θ)
    (hsymm : ∀ x ∈ V, ∀ i j, a i j x = a j i x)
    (hell : ∀ x ∈ V, ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (hb : ∀ x ∈ V, ∀ i, |b i x| ≤ Mb)
    {u : E n → ℝ} (hu : ContDiffOn ℝ 2 u V) (huc : ContinuousOn u (closure V))
    (hK : ∀ x ∈ V, -(∑ i, ∑ j, a i j x *
        iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        ∑ i, b i x * fderiv ℝ u x (EuclideanSpace.single i 1) ≤ 0)
    {M : ℝ} (hM : ∀ z ∈ frontier V, u z ≤ M) :
    ∀ x ∈ closure V, u x ≤ M := by
  classical
  intro x hx
  set e : Fin n → E n := fun i => EuclideanSpace.single i 1 with he
  set i₀ : Fin n := ⟨0, hn⟩
  set lam : ℝ := max Mb 0 / θ + 1 with hlam_def
  have hlam : 0 < lam := by positivity
  have hθlam : θ * (lam - 1) = max Mb 0 := by
    rw [hlam_def]; field_simp; ring
  set ℓ : E n →L[ℝ] ℝ := lam • EuclideanSpace.proj i₀ with hℓ
  set v : E n → ℝ := fun y => Real.exp (ℓ y) with hv
  have hvc : ContDiff ℝ 2 v := ContDiff.exp ℓ.contDiff
  have hℓe : ∀ i, ℓ (e i) = if i = i₀ then lam else 0 := by
    intro i
    by_cases h : i = i₀ <;> simp [hℓ, he, h, eq_comm]
  have hKv : ∀ y ∈ V, -(∑ i, ∑ j, a i j y * iteratedFDeriv ℝ 2 v y ![e i, e j]) +
      ∑ i, b i y * fderiv ℝ v y (e i) < 0 := by
    intro y hy
    have hD2 : ∀ i j, iteratedFDeriv ℝ 2 v y ![e i, e j] =
        Real.exp (ℓ y) * (ℓ (e i) * ℓ (e j)) := fun i j => by
      rw [barrier_iteratedFDeriv_two ℓ y, mul_assoc]
    have hD1 : ∀ i, fderiv ℝ v y (e i) = Real.exp (ℓ y) * ℓ (e i) := fun i => by
      rw [(barrier_hasFDerivAt ℓ y).fderiv]; simp
    simp only [hD2, hD1]
    have hq := hell y hy (fun i => ℓ (e i))
    have hsq : ∑ i, ℓ (e i) ^ 2 = lam ^ 2 := by simp [hℓe]
    have hlin : ∑ i, b i y * (Real.exp (ℓ y) * ℓ (e i)) =
        Real.exp (ℓ y) * (lam * b i₀ y) := by
      simp [hℓe]
      ring
    have hquad : ∑ i, ∑ j, a i j y * (Real.exp (ℓ y) * (ℓ (e i) * ℓ (e j))) =
        Real.exp (ℓ y) * ∑ i, ∑ j, a i j y * ℓ (e i) * ℓ (e j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hlin, hquad]
    rw [hsq] at hq
    have hb0 : b i₀ y ≤ max Mb 0 :=
      (le_abs_self _).trans ((hb y hy i₀).trans (le_max_left _ _))
    have hexp := Real.exp_pos (ℓ y)
    have key : lam * b i₀ y < ∑ i, ∑ j, a i j y * ℓ (e i) * ℓ (e j) := by
      nlinarith [mul_le_mul_of_nonneg_left hb0 hlam.le]
    nlinarith [mul_lt_mul_of_pos_left key hexp]
  have hVc : IsCompact (closure V) := hVb.isCompact_closure
  obtain ⟨R, hR⟩ := hVc.exists_bound_of_continuousOn hvc.continuous.continuousOn
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x hx)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (R + 1) with hε_def
  have hε : 0 < ε := by positivity
  set w : E n → ℝ := u + ε • v with hw
  have hwc : ContinuousOn w (closure V) :=
    huc.add (continuousOn_const.smul hvc.continuous.continuousOn)
  obtain ⟨y, hy, hymax⟩ := hVc.exists_isMaxOn ⟨x, hx⟩ hwc
  have hyV : y ∉ V := by
    intro hyV
    have huy : ContDiffAt ℝ 2 u y := hu.contDiffAt (hV.mem_nhds hyV)
    have hvy : ContDiffAt ℝ 2 (ε • v) y := hvc.contDiffAt.const_smul ε
    have hwy : ContDiffAt ℝ 2 w y := huy.add hvy
    have hloc : IsLocalMax w y :=
      Filter.mem_of_superset (hV.mem_nhds hyV) fun z hz => hymax (subset_closure hz)
    have hA : (Matrix.of fun i j => a i j y).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · exact Matrix.isHermitian_iff_isSymm.mpr
          (Matrix.IsSymm.ext fun i j => by simp [hsymm y hyV i j])
      · intro ξ
        have hq := (mul_nonneg hθ.le (Finset.sum_nonneg fun i _ => sq_nonneg (ξ i))).trans
          (hell y hyV ξ)
        convert hq using 1
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring
    have hH := weighted_hessian_nonpos hwy hloc hA
    have hg := hloc.fderiv_eq_zero
    have hD2 : ∀ i j, iteratedFDeriv ℝ 2 w y ![e i, e j] =
        iteratedFDeriv ℝ 2 u y ![e i, e j] + ε * iteratedFDeriv ℝ 2 v y ![e i, e j] := by
      intro i j
      rw [hw, iteratedFDeriv_add_apply huy hvy, iteratedFDeriv_const_smul_apply hvc.contDiffAt]
      simp
    have hfw : fderiv ℝ w y = fderiv ℝ u y + ε • fderiv ℝ v y := by
      rw [hw, fderiv_add (huy.differentiableAt two_ne_zero)
        (hvy.differentiableAt two_ne_zero), fderiv_const_smul
        (hvc.contDiffAt.differentiableAt two_ne_zero)]
    have hD1 : ∀ i, fderiv ℝ u y (e i) = -(ε * fderiv ℝ v y (e i)) := by
      intro i
      have h := congrArg (fun L => L (e i)) hg
      rw [hfw] at h
      simp at h
      linarith
    have hKu := hK y hyV
    have hKvy := hKv y hyV
    replace hH : ∑ i, ∑ j, a i j y * iteratedFDeriv ℝ 2 w y ![e i, e j] ≤ 0 := hH
    replace hKu : -(∑ i, ∑ j, a i j y * iteratedFDeriv ℝ 2 u y ![e i, e j]) +
        ∑ i, b i y * fderiv ℝ u y (e i) ≤ 0 := hKu
    simp only [hD2, mul_add, Finset.sum_add_distrib] at hH
    simp only [hD1, mul_neg, Finset.sum_neg_distrib] at hKu
    have h1 : ∑ i, ∑ j, a i j y * (ε * iteratedFDeriv ℝ 2 v y ![e i, e j]) =
        ε * ∑ i, ∑ j, a i j y * iteratedFDeriv ℝ 2 v y ![e i, e j] := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have h2 : ∑ i, b i y * (ε * fderiv ℝ v y (e i)) =
        ε * ∑ i, b i y * fderiv ℝ v y (e i) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      ring
    rw [h1] at hH
    rw [h2] at hKu
    nlinarith [mul_neg_of_pos_of_neg hε hKvy]
  have hyF : y ∈ frontier V := ⟨hy, by rw [hV.interior_eq]; exact hyV⟩
  have hwx : w x ≤ w y := hymax hx
  simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwx
  have hvx : 0 < v x := Real.exp_pos _
  have hvyR : v y ≤ R := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hR y hy)
  have hεR : ε * R ≤ δ := by
    rw [hε_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hMy := hM y hyF
  nlinarith [mul_le_mul_of_nonneg_left hvyR hε.le, mul_pos hε hvx]

/-- **Weak maximum principle for nondivergence-form uniformly elliptic operators.**
Let $n > 0$ and let $U \subseteq \mathbb{R}^n$ be a nonempty bounded open set. Let
$Lu = -\sum_{i,j} a^{ij} \partial_i \partial_j u + \sum_i b^i \partial_i u + c u$ be uniformly
elliptic on $U$ with constant $\theta > 0$: $a^{ij} = a^{ji}$ and
$\theta \sum_i \xi_i^2 \le \sum_{i,j} a^{ij}(x) \xi_i \xi_j$ for all $x \in U$ and
$\xi \in \mathbb{R}^n$, with coefficients $a^{ij}$, $b^i$, $c$ continuous and bounded on $U$.
Let $u \in C^2(U)$ be continuous on $\overline{U}$ with $Lu \le 0$ on $U$. Then:

1. if $c = 0$ on $U$, then $u$ attains its maximum over $\overline{U}$ at a point of
   $\partial U$;
2. if $c \ge 0$ on $U$, then $u^+ = \max(u, 0)$ attains its maximum over $\partial U$ at some
   $y \in \partial U$, and $u(x) \le \max(u(y), 0)$ for every $x \in \overline{U}$.

Here $\partial U$ is the topological boundary of $U$. The nonemptiness and positive dimension
assumptions ensure that the boundary maxima exist. The sources state the conclusions as
$\max_{\overline{U}} u = \max_{\partial U} u$ and
$\max_{\overline{U}} u \le \max_{\partial U} u^+$; that the maxima are attained is derived
here.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §6.4.1,
Theorems 1 and 2, pp. 344–346, https://doi.org/10.1090/gsm/019.

Source: D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Springer, 2001, §3.1, Theorem 3.1 and Corollary 3.2, pp. 32–33,
https://doi.org/10.1007/978-3-642-61798-0. -/
theorem weak_maximum_principle {n : ℕ} (hn : 0 < n) {U : Set (E n)}
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c : E n → ℝ)
    (θ : ℝ) (L : (E n → ℝ) → E n → ℝ)
    (hL : IsUniformlyElliptic n U a b c θ L)
    (ha_cont : ∀ i j, ContinuousOn (a i j) U)
    (ha_bdd : ∀ i j, ∃ M : ℝ, ∀ x ∈ U, |a i j x| ≤ M)
    (hb_cont : ∀ i, ContinuousOn (b i) U)
    (hb_bdd : ∀ i, ∃ M : ℝ, ∀ x ∈ U, |b i x| ≤ M)
    (hc_cont : ContinuousOn c U) (hc_bdd : ∃ M : ℝ, ∀ x ∈ U, |c x| ≤ M)
    (u : E n → ℝ) (hu_C2 : ContDiffOn ℝ 2 u U)
    (hu_cont : ContinuousOn u (closure U)) (hLu : ∀ x ∈ U, L u x ≤ 0) :
    ((∀ x ∈ U, c x = 0) → ∃ y ∈ frontier U, IsMaxOn u (closure U) y) ∧
      ((∀ x ∈ U, 0 ≤ c x) →
        ∃ y ∈ frontier U, IsMaxOn (fun x => max (u x) 0) (frontier U) y ∧
          ∀ x ∈ closure U, u x ≤ max (u y) 0) := by
  classical
  have _ := ha_cont
  have _ := ha_bdd
  have _ := hb_cont
  have _ := hc_cont
  have _ := hc_bdd
  obtain ⟨⟨hU, hsymm, hform⟩, hθ, hell⟩ := hL
  choose Mb hMb using hb_bdd
  have hb : ∀ x ∈ U, ∀ i, |b i x| ≤ ∑ j, |Mb j| := fun x hx i =>
    (hMb i x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (Mb j)) (Finset.mem_univ i)))
  have hsymm' : ∀ x ∈ U, ∀ i j, a i j x = a j i x := fun x hx i j => hsymm i j x hx
  have hKform : ∀ x ∈ U, L u x = -(∑ i, ∑ j, a i j x *
        iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        ∑ i, b i x * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x := by
    intro x hx
    rw [hform u hu_C2 x hx]
    have hux : ContDiffAt ℝ 2 u x := hu_C2.contDiffAt (hU.mem_nhds hx)
    simp only [partialDeriv_partialDeriv_eq hux]
    rfl
  have hFc : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hFne : (frontier U).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hne_univ : U ≠ univ := by
      rintro rfl
      exact NormedSpace.unbounded_univ ℝ (E n) hUb
    exact nonempty_frontier_iff.mpr ⟨hne, hne_univ⟩
  have huF : ContinuousOn u (frontier U) := hu_cont.mono frontier_subset_closure
  refine ⟨fun hc0 => ?_, fun hcn => ?_⟩
  · obtain ⟨y, hy, hymax⟩ := hFc.exists_isMaxOn hFne huF
    refine ⟨y, hy, fun x hx => ?_⟩
    refine le_of_frontier_le hn hU hUb a b hθ hsymm' hell hb hu_C2 hu_cont
      (fun z hz => ?_) (fun z hz => hymax hz) x hx
    have h := hLu z hz
    rw [hKform z hz, hc0 z hz] at h
    linarith
  · obtain ⟨y, hy, hymax⟩ := hFc.exists_isMaxOn hFne
      ((continuous_id.max continuous_const).comp_continuousOn huF)
    refine ⟨y, hy, hymax, fun x hx => ?_⟩
    have hbd : ∀ z ∈ frontier U, u z ≤ max (u y) 0 := fun z hz =>
      (le_max_left _ _).trans (hymax hz)
    by_cases hxU : x ∈ U
    swap
    · exact hbd x ⟨hx, by rwa [hU.interior_eq]⟩
    by_cases hux' : u x ≤ 0
    · exact hux'.trans (le_max_right _ _)
    have hux : 0 < u x := lt_of_not_ge hux'
    set V := U ∩ u ⁻¹' Ioi 0 with hV_def
    have hVo : IsOpen V := hu_C2.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
    have hVU : V ⊆ U := inter_subset_left
    refine le_of_frontier_le hn hVo (hUb.subset hVU) a b hθ (fun z hz => hsymm' z (hVU hz))
      (fun z hz => hell z (hVU hz)) (fun z hz => hb z (hVU hz)) (hu_C2.mono hVU)
      (hu_cont.mono (closure_mono hVU)) ?_ ?_ x (subset_closure ⟨hxU, hux⟩)
    · intro z hz
      have h := hLu z hz.1
      rw [hKform z hz.1] at h
      have : 0 ≤ c z * u z := mul_nonneg (hcn z hz.1) (le_of_lt hz.2)
      linarith
    · intro z hz
      have hzc : z ∈ closure U := closure_mono hVU hz.1
      by_cases hzU : z ∈ U
      · have hzV : z ∉ V := fun h => hz.2 (by rwa [hVo.interior_eq])
        have : u z ≤ 0 := le_of_not_gt fun h => hzV ⟨hzU, h⟩
        exact this.trans (le_max_right _ _)
      · exact hbd z ⟨hzc, by rwa [hU.interior_eq]⟩

end MathlibExt.Analysis.WeakMaximumPrincipleWanted

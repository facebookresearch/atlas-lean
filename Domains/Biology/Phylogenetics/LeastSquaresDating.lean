/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted least-squares dating of serially sampled trees

A rooted tree has its nodes numbered $1, \dots, 2n - 1$: the root is $1$, the internal nodes are
$1, \dots, n - 1$ and the tips are $n, \dots, 2n - 1$, and $a(i)$ is the parent of node $i \ge 2$.
Each branch $(a(i), i)$ carries a length $b_i \ge 0$ estimated from an alignment of $s$ sites, the
tip dates are known, and the internal dates $t_1, \dots, t_{n-1}$ and the substitution rate
$\omega$ are to be estimated. Under the Gaussian clock model $b_i = \omega (t_i - t_{a(i)}) +
\varepsilon_i$ with independent $\varepsilon_i \sim \mathcal N(0, \sigma_i^2)$ and the smoothed
variance estimate $\hat\sigma_i^2 = (b_i + c/s)/s$, the estimates minimize the weighted
least-squares criterion `wlsDatingCriterion`,

$$
\varphi(\omega, t_1, \dots, t_{n-1}) = \sum_{i=2}^{2n-1} w_i \bigl(b_i - \omega (t_i -
  t_{a(i)})\bigr)^2, \qquad w_i = 1/\hat\sigma_i^2.
$$

## Main results

* `wlsDatingCriterion_weight_pos`: for $s \ge 1$, $c > 0$ and $b_i \ge 0$, every weight
  $w_i = 1/\hat\sigma_i^2$ is positive.
* `wlsDatingCriterion_minimizer`: for $s \ge 1$, $c > 0$, $b_i \ge 0$, a tree in which
  every parent is an internal node and every internal node descends from the root, and tip dates
  that are not all equal: in the variables $\beta_i = \omega t_i$ the criterion is the function
  $\psi(\omega, \beta)$ given by the same sum with rate $1$, internal dates $\beta$ and tip dates
  $\omega t_i$; $\psi$ is strictly convex on
  $\mathbb R \times \mathbb R^{n-1}$ and has exactly one minimizer $(\omega^*, \beta^*)$; the map
  $(\omega, t) \mapsto (\omega, \omega t)$ is a bijection of $\{\omega > 0\} \times
  \mathbb R^{n-1}$ onto itself; and $\varphi$ has a minimizer over $\omega > 0$ if and only if
  $\omega^* > 0$, which is then unique and equal to $(\omega^*, \beta^*/\omega^*)$.
* `not_convexOn_wlsDatingCriterion`: for the tree with two tips dated $0$ and $1$, both branch
  lengths $2$, $s \ge 1$ and $c > 0$, $\varphi$ is not convex on $\{\omega > 0\} \times \mathbb R$.
* `wlsDatingCriterion_not_identifiable`: if every parent is an internal node and every tip has the
  same date, then every value of $\varphi$ is taken at every rate $\omega' \ne 0$, and every
  minimizer of $\varphi$ over $\omega > 0$ is matched by a minimizer at every rate
  $\omega' > 0$.
* `hasLaw_relaxedClock`: if a branch of duration $\Delta \ge 0$ has a rate
  $R \sim \mathcal N(\omega, \xi^2)$ with $\omega \ge 0$, independent of a noise
  $E \sim \mathcal N(0, \omega \Delta / s)$ with $s \ge 1$, then its length $R \Delta + E$ is
  $\mathcal N(\omega \Delta, \xi^2 \Delta^2 + \omega \Delta / s)$, and for $\omega > 0$ this
  variance increases strictly with $\Delta \ge 0$.

## Implementation notes

The internal dates are a vector indexed by `Fin (n - 1)`, the date of internal node $i$ at index
$i - 1$; the branch lengths and the tip dates are functions on the node numbers, of which only the
values at $2, \dots, 2n - 1$ and at $n, \dots, 2n - 1$ enter. The tree enters through two
hypotheses: every node $i \in \{2, \dots, 2n - 1\}$ has an internal parent $a(i)$, and every
internal node reaches the root $1$ by iterating $a$. The results need no more of the tree, so it
need not be binary. Lean reads a quotient with denominator $0$ as $0$, so for $s = 0$ every weight
and the criterion are $0$; the results assume $s \ge 1$ and $c > 0$.

The source states that $\psi$, its Eq. (2b), is a convex quadratic form with a unique minimum, and
that the criterion, its Eq. (2), therefore has a unique minimum. The conditions that the tip dates
are not all equal and that $\omega^* > 0$ are derived here, with all the proofs: $\psi$ is a
positive-weighted sum of squares of affine functions whose linear part is injective when two tip
dates differ, so the convex-combination identity for squares makes it strictly convex; it tends to
infinity at infinity, by the positive minimum of its quadratic part on the unit sphere, so it has
a minimizer; and a minimizer of $\varphi$ over $\omega > 0$ is carried to a minimizer of $\psi$
over $\omega > 0$, which can exist only at the global one, as a small step towards that one
lowers $\psi$ and keeps $\omega > 0$.

## References

* T.-H. To, M. Jung, S. Lycett and O. Gascuel, "Fast dating using least-squares criteria and
  algorithms", Systematic Biology 65 (2016) 82–97, doi:10.1093/sysbio/syv068, sections
  "Preliminaries and Notation", "Probabilistic Model and Objective Function" and "Outline of the
  Approach", Eqs. (1)–(4) and (2b); the version read is the one in PubMed Central (PMC4678253).
  Its Online Appendix, with the proof of the unique minimum, is not read.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace Domains.Biology.Phylogenetics.LeastSquaresDating

/-- The **weighted least-squares dating criterion**. Let $n$ and $s$ be natural numbers, and let a
rooted tree have its nodes numbered $1, \dots, 2n - 1$, with internal nodes $1, \dots, n - 1$, tips
$n, \dots, 2n - 1$ and parent $a(i)$ of node $i \ge 2$. For real branch lengths $b_i$ estimated
from $s$ sites, real tip dates $t_n, \dots, t_{2n-1}$ (`tip`), a real constant $c$, a real rate
$\omega$ of any sign and real internal dates $t_1, \dots, t_{n-1}$ (`t`, with $t_i$ at index
$i - 1$), the criterion is

$$
\varphi(\omega, t_1, \dots, t_{n-1}) = \sum_{i=2}^{2n-1} w_i \bigl(b_i - \omega (t_i -
  t_{a(i)})\bigr)^2, \qquad w_i = \frac{1}{\hat\sigma_i^2}, \quad \hat\sigma_i^2 =
  \frac{b_i + c/s}{s}.
$$

A quotient with denominator $0$, and the inverse of $0$, are read as $0$. So for $s = 0$ every
weight is $0$ and $\varphi$ is $0$, and a branch with $b_i = -c/s$ has weight $0$. For $n \le 1$
the sum is empty and $\varphi$ is $0$.

Source: T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97,
Eqs. (2) and (4). -/
noncomputable def wlsDatingCriterion (n s : ℕ) (c : ℝ) (a : ℕ → ℕ) (b tip : ℕ → ℝ) (ω : ℝ)
    (t : Fin (n - 1) → ℝ) : ℝ :=
  let date : ℕ → ℝ := fun i => if h : 1 ≤ i ∧ i < n then t ⟨i - 1, by omega⟩ else tip i
  ∑ i ∈ Icc 2 (2 * n - 1), ((b i + c / s) / s)⁻¹ * (b i - ω * (date i - date (a i))) ^ 2

section Proofs

variable {n s : ℕ} {c : ℝ} {a : ℕ → ℕ} {b tip : ℕ → ℝ}

/-- The date of node `i`: the internal date at index `i - 1` for `1 ≤ i < n`, else `tip i`. -/
private def dateOf (n : ℕ) (tip : ℕ → ℝ) (t : Fin (n - 1) → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i < n then t ⟨i - 1, by omega⟩ else tip i

private theorem wlsDatingCriterion_eq (n s : ℕ) (c : ℝ) (a : ℕ → ℕ) (b tip : ℕ → ℝ) (ω : ℝ)
    (t : Fin (n - 1) → ℝ) :
    wlsDatingCriterion n s c a b tip ω t = ∑ i ∈ Icc 2 (2 * n - 1),
      ((b i + c / s) / s)⁻¹ * (b i - ω * (dateOf n tip t i - dateOf n tip t (a i))) ^ 2 :=
  rfl

/-- The node values of the rescaled criterion at `p = (ω, β)`: `β` at the internal nodes,
`ω * tip i` at the others. -/
private def node (n : ℕ) (tip : ℕ → ℝ) (p : ℝ × (Fin (n - 1) → ℝ)) (i : ℕ) : ℝ :=
  dateOf n (fun j => p.1 * tip j) p.2 i

private theorem node_add (p q : ℝ × (Fin (n - 1) → ℝ)) (i : ℕ) :
    node n tip (p + q) i = node n tip p i + node n tip q i := by
  unfold node dateOf
  split_ifs <;> simp [add_mul]

private theorem node_smul (r : ℝ) (p : ℝ × (Fin (n - 1) → ℝ)) (i : ℕ) :
    node n tip (r • p) i = r * node n tip p i := by
  unfold node dateOf
  split_ifs <;> simp [mul_assoc]

private theorem node_sub (p q : ℝ × (Fin (n - 1) → ℝ)) (i : ℕ) :
    node n tip (p - q) i = node n tip p i - node n tip q i := by
  unfold node dateOf
  split_ifs <;> simp [sub_mul]

private theorem node_zero (i : ℕ) : node n tip 0 i = 0 := by
  simpa using node_smul (n := n) (tip := tip) 0 0 i

private theorem continuous_node (i : ℕ) :
    Continuous fun p : ℝ × (Fin (n - 1) → ℝ) => node n tip p i := by
  unfold node dateOf
  split_ifs <;> fun_prop

private theorem rescaled_eq (p : ℝ × (Fin (n - 1) → ℝ)) :
    wlsDatingCriterion n s c a b (fun i => p.1 * tip i) 1 p.2 = ∑ i ∈ Icc 2 (2 * n - 1),
      ((b i + c / s) / s)⁻¹ * (b i - (node n tip p i - node n tip p (a i))) ^ 2 := by
  rw [wlsDatingCriterion_eq]
  simp only [one_mul]
  rfl

private theorem dateOf_smul (r : ℝ) (t : Fin (n - 1) → ℝ) (i : ℕ) :
    dateOf n (fun j => r * tip j) (r • t) i = r * dateOf n tip t i := by
  unfold dateOf
  split_ifs <;> simp

private theorem criterion_eq_rescaled (ω : ℝ) (t : Fin (n - 1) → ℝ) :
    wlsDatingCriterion n s c a b tip ω t =
      wlsDatingCriterion n s c a b (fun i => ω * tip i) 1 (ω • t) := by
  rw [wlsDatingCriterion_eq, wlsDatingCriterion_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [dateOf_smul, dateOf_smul]
  ring

private theorem weight_pos (hs : 0 < s) (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    0 < ((x + c / s) / s)⁻¹ := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  positivity

/-- Along a path to the root, the node values of a vector with equal values across every branch
are those of the root. -/
private theorem node_eq_root (ha : ∀ i ∈ Icc 2 (2 * n - 1), a i ∈ Icc 1 (n - 1))
    {d : ℝ × (Fin (n - 1) → ℝ)}
    (hd : ∀ i ∈ Icc 2 (2 * n - 1), node n tip d i = node n tip d (a i)) :
    ∀ k j, j ∈ Icc 1 (n - 1) → a^[k] j = 1 → node n tip d j = node n tip d 1 := by
  intro k
  induction k with
  | zero =>
    intro j _ hj
    simp only [Function.iterate_zero, id_eq] at hj
    rw [hj]
  | succ k ih =>
    intro j hj hk
    by_cases h1 : j = 1
    · rw [h1]
    · have hj2 : j ∈ Icc 2 (2 * n - 1) := by
        simp only [mem_Icc] at hj ⊢
        omega
      rw [hd j hj2]
      exact ih (a j) (ha j hj2) (by rwa [Function.iterate_succ_apply] at hk)

/-- The linear part of the rescaled criterion is injective when two tip dates differ. -/
private theorem eq_zero_of_links (ha : ∀ i ∈ Icc 2 (2 * n - 1), a i ∈ Icc 1 (n - 1))
    (hroot : ∀ i ∈ Icc 1 (n - 1), ∃ k, a^[k] i = 1)
    (htip : ∃ i ∈ Icc n (2 * n - 1), ∃ j ∈ Icc n (2 * n - 1), tip i ≠ tip j)
    {d : ℝ × (Fin (n - 1) → ℝ)}
    (hd : ∀ i ∈ Icc 2 (2 * n - 1), node n tip d i = node n tip d (a i)) : d = 0 := by
  have hn : 2 ≤ n := by
    obtain ⟨i, hi, j, hj, hij⟩ := htip
    have hne : i ≠ j := fun h => hij (h ▸ rfl)
    simp only [mem_Icc] at hi hj
    omega
  have hint : ∀ j ∈ Icc 1 (n - 1), node n tip d j = node n tip d 1 := fun j hj => by
    obtain ⟨k, hk⟩ := hroot j hj
    exact node_eq_root ha hd k j hj hk
  have htips : ∀ i ∈ Icc n (2 * n - 1), d.1 * tip i = node n tip d 1 := by
    intro i hi
    have hi2 : i ∈ Icc 2 (2 * n - 1) := by
      simp only [mem_Icc] at hi ⊢
      omega
    have h := hd i hi2
    rw [hint (a i) (ha i hi2)] at h
    have hni : ¬(1 ≤ i ∧ i < n) := by
      simp only [mem_Icc] at hi
      omega
    simpa [node, dateOf, hni] using h
  obtain ⟨i, hi, j, hj, hij⟩ := htip
  have hω : d.1 = 0 := by
    have h1 := htips i hi
    have h2 := htips j hj
    have h3 : d.1 * (tip i - tip j) = 0 := by rw [mul_sub, h1, h2, sub_self]
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hij
  have hroot0 : node n tip d 1 = 0 := by rw [← htips i hi, hω, zero_mul]
  refine Prod.ext hω (funext fun m => ?_)
  have hm : (m : ℕ) + 1 ∈ Icc 1 (n - 1) := by
    simp only [mem_Icc]
    omega
  have h := hint _ hm
  rw [hroot0] at h
  have hc : 1 ≤ (m : ℕ) + 1 ∧ (m : ℕ) + 1 < n := by omega
  simpa [node, dateOf, hc] using h

private theorem strictConvexOn_rescaled (hs : 0 < s) (hc : 0 < c)
    (hb : ∀ i ∈ Icc 2 (2 * n - 1), 0 ≤ b i) (ha : ∀ i ∈ Icc 2 (2 * n - 1), a i ∈ Icc 1 (n - 1))
    (hroot : ∀ i ∈ Icc 1 (n - 1), ∃ k, a^[k] i = 1)
    (htip : ∃ i ∈ Icc n (2 * n - 1), ∃ j ∈ Icc n (2 * n - 1), tip i ≠ tip j) :
    StrictConvexOn ℝ Set.univ fun p : ℝ × (Fin (n - 1) → ℝ) =>
      wlsDatingCriterion n s c a b (fun i => p.1 * tip i) 1 p.2 := by
  refine ⟨convex_univ, fun x _ y _ hxy θ₁ θ₂ h₁ h₂ h12 => ?_⟩
  simp only [rescaled_eq, smul_eq_mul]
  have hnode : ∀ i, node n tip (θ₁ • x + θ₂ • y) i =
      θ₁ * node n tip x i + θ₂ * node n tip y i := fun i => by
    rw [node_add, node_smul, node_smul]
  simp only [hnode]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  have key : ∀ i ∈ Icc 2 (2 * n - 1),
      ((b i + c / s) / s)⁻¹ * (b i - (θ₁ * node n tip x i + θ₂ * node n tip y i -
          (θ₁ * node n tip x (a i) + θ₂ * node n tip y (a i)))) ^ 2 +
        θ₁ * θ₂ * ((b i + c / s) / s)⁻¹ * ((node n tip x i - node n tip x (a i)) -
          (node n tip y i - node n tip y (a i))) ^ 2 =
      θ₁ * (((b i + c / s) / s)⁻¹ * (b i - (node n tip x i - node n tip x (a i))) ^ 2) +
        θ₂ * (((b i + c / s) / s)⁻¹ * (b i - (node n tip y i - node n tip y (a i))) ^ 2) := by
    intro i _
    obtain rfl : θ₂ = 1 - θ₁ := by linarith
    ring
  rw [← sum_congr rfl key, sum_add_distrib]
  have hpos : 0 < ∑ i ∈ Icc 2 (2 * n - 1), θ₁ * θ₂ * ((b i + c / s) / s)⁻¹ *
      ((node n tip x i - node n tip x (a i)) - (node n tip y i - node n tip y (a i))) ^ 2 := by
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ Icc 2 (2 * n - 1),
        node n tip x i - node n tip x (a i) ≠ node n tip y i - node n tip y (a i) := by
      by_contra hcon
      push Not at hcon
      apply hxy
      have h0 := eq_zero_of_links ha hroot htip (d := x - y) fun i hi => by
        rw [node_sub, node_sub]
        linarith [hcon i hi]
      exact sub_eq_zero.1 h0
    refine sum_pos' (fun j hj => ?_) ⟨i, hi, ?_⟩
    · have := weight_pos hs hc (hb j hj)
      positivity
    · have hw := weight_pos hs hc (hb i hi)
      have hsq : 0 < ((node n tip x i - node n tip x (a i)) -
          (node n tip y i - node n tip y (a i))) ^ 2 := by
        have : (node n tip x i - node n tip x (a i)) -
            (node n tip y i - node n tip y (a i)) ≠ 0 := sub_ne_zero.2 hne
        positivity
      positivity
  linarith

private theorem exists_isMinOn_rescaled (hs : 0 < s) (hc : 0 < c)
    (hb : ∀ i ∈ Icc 2 (2 * n - 1), 0 ≤ b i) (ha : ∀ i ∈ Icc 2 (2 * n - 1), a i ∈ Icc 1 (n - 1))
    (hroot : ∀ i ∈ Icc 1 (n - 1), ∃ k, a^[k] i = 1)
    (htip : ∃ i ∈ Icc n (2 * n - 1), ∃ j ∈ Icc n (2 * n - 1), tip i ≠ tip j) :
    ∃ p, IsMinOn (fun p : ℝ × (Fin (n - 1) → ℝ) =>
      wlsDatingCriterion n s c a b (fun i => p.1 * tip i) 1 p.2) Set.univ p := by
  set w : ℕ → ℝ := fun i => ((b i + c / s) / s)⁻¹ with hw_def
  let L : ℝ × (Fin (n - 1) → ℝ) → ℕ → ℝ := fun p i => node n tip p i - node n tip p (a i)
  let Q : ℝ × (Fin (n - 1) → ℝ) → ℝ := fun p => ∑ i ∈ Icc 2 (2 * n - 1), w i * L p i ^ 2
  have hwpos : ∀ i ∈ Icc 2 (2 * n - 1), 0 < w i := fun i hi => weight_pos hs hc (hb i hi)
  have hLcont : ∀ i, Continuous fun p => L p i := fun i =>
    (continuous_node i).sub (continuous_node (a i))
  have hQcont : Continuous Q :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hLcont i).pow 2)
  have hQhom : ∀ (r : ℝ) p, Q (r • p) = r ^ 2 * Q p := by
    intro r p
    simp only [Q, L, node_smul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hQpos : ∀ p, p ≠ 0 → 0 < Q p := by
    intro p hp
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ Icc 2 (2 * n - 1), L p i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hp (eq_zero_of_links ha hroot htip fun i hi => sub_eq_zero.1 (hcon i hi))
    refine sum_pos' (fun j hj => ?_) ⟨i, hi, ?_⟩
    · have := hwpos j hj
      positivity
    · have := hwpos i hi
      positivity
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ℝ × (Fin (n - 1) → ℝ)) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hQcont.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hκ : 0 < Q u := hQpos u hu0
  have hQlow : ∀ p, Q u * ‖p‖ ^ 2 ≤ Q p := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      have := hQhom 0 0
      simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul] at this
      rw [this]
    · have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp
      have hmem : ‖p‖⁻¹ • p ∈ Metric.sphere (0 : ℝ × (Fin (n - 1) → ℝ)) 1 := by
        simp [norm_smul, hpn.ne']
      have h1 := isMinOn_iff.1 hmin _ hmem
      rw [hQhom] at h1
      have h2 : Q u * ‖p‖ ^ 2 ≤ ‖p‖⁻¹ ^ 2 * Q p * ‖p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have h3 : ‖p‖⁻¹ ^ 2 * Q p * ‖p‖ ^ 2 = Q p := by
        field_simp
      linarith
  set K : ℝ := ∑ i ∈ Icc 2 (2 * n - 1), w i * b i ^ 2
  have hlow : ∀ p : ℝ × (Fin (n - 1) → ℝ), Q u / 2 * ‖p‖ ^ 2 - K ≤
      wlsDatingCriterion n s c a b (fun i => p.1 * tip i) 1 p.2 := by
    intro p
    have hterm : ∀ i ∈ Icc 2 (2 * n - 1), w i * L p i ^ 2 / 2 - w i * b i ^ 2 ≤
        w i * (b i - L p i) ^ 2 := by
      intro i hi
      have := hwpos i hi
      nlinarith [sq_nonneg (b i - L p i / 2), mul_nonneg this.le (sq_nonneg (b i - L p i / 2))]
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, ← sum_div] at hsum
    rw [rescaled_eq]
    have := hQlow p
    simp only [Q] at this
    change _ ≤ ∑ i ∈ Icc 2 (2 * n - 1), w i * (b i - L p i) ^ 2
    linarith
  have hcont : Continuous fun p : ℝ × (Fin (n - 1) → ℝ) =>
      wlsDatingCriterion n s c a b (fun i => p.1 * tip i) 1 p.2 := by
    simp only [rescaled_eq]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_const.sub (hLcont i)).pow 2)
  have hlim : Tendsto (fun p : ℝ × (Fin (n - 1) → ℝ) => Q u / 2 * ‖p‖ ^ 2 - K)
      (cocompact _) atTop := by
    have h1 : Tendsto (fun r : ℝ => Q u / 2 * r ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
    have h2 := tendsto_atTop_add_const_right _ (-K) h1
    have h3 := h2.comp (tendsto_norm_cocompact_atTop (E := ℝ × (Fin (n - 1) → ℝ)))
    simp only [Function.comp_def, ← sub_eq_add_neg] at h3
    exact h3
  obtain ⟨p, hp⟩ := hcont.exists_forall_le (tendsto_atTop_mono hlow hlim)
  exact ⟨p, isMinOn_univ_iff.2 hp⟩

/-- Minimizers over `ω > 0` of `φ = ψ ∘ (ω, t) ↦ (ω, ω t)` for a strictly convex `ψ` with a
global minimizer `p`. -/
private theorem transfer {m : ℕ} {φ ψ : ℝ × (Fin m → ℝ) → ℝ}
    (hφ : ∀ q, φ q = ψ (q.1, q.1 • q.2)) (hconv : StrictConvexOn ℝ Set.univ ψ)
    {p : ℝ × (Fin m → ℝ)} (hp : IsMinOn ψ Set.univ p) :
    ((∃ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ)),
        IsMinOn φ (Set.Ioi 0 ×ˢ Set.univ) q) ↔ 0 < p.1) ∧
      (0 < p.1 → ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ)),
        (IsMinOn φ (Set.Ioi 0 ×ˢ Set.univ) q ↔ q = (p.1, p.1⁻¹ • p.2))) := by
  set D : Set (ℝ × (Fin m → ℝ)) := Set.Ioi 0 ×ˢ Set.univ with hD
  have hmemD : ∀ z : ℝ × (Fin m → ℝ), z ∈ D ↔ 0 < z.1 := fun z => by simp [hD]
  have hsurj : ∀ z : ℝ × (Fin m → ℝ), 0 < z.1 → ψ z = φ (z.1, z.1⁻¹ • z.2) := by
    intro z hz
    rw [hφ]
    change ψ z = ψ (z.1, z.1 • z.1⁻¹ • z.2)
    rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
  have hmin_on : ∀ q ∈ D, IsMinOn φ D q → ∀ z ∈ D, ψ (q.1, q.1 • q.2) ≤ ψ z := by
    intro q _ hq z hz
    have hz' : 0 < z.1 := (hmemD z).1 hz
    rw [← hφ, hsurj z hz']
    exact isMinOn_iff.1 hq _ ((hmemD _).2 hz')
  have huniq : ∀ z, IsMinOn ψ Set.univ z → z = p := fun z hz =>
    hconv.eq_of_isMinOn hz hp (Set.mem_univ _) (Set.mem_univ _)
  have hstar : 0 < p.1 → IsMinOn φ D (p.1, p.1⁻¹ • p.2) := by
    intro hp1
    refine isMinOn_iff.2 fun q hq => ?_
    rw [← hsurj p hp1, hφ]
    exact isMinOn_univ_iff.1 hp _
  refine ⟨⟨?_, fun hp1 => ⟨(p.1, p.1⁻¹ • p.2), (hmemD (p.1, p.1⁻¹ • p.2)).2 hp1, hstar hp1⟩⟩,
    fun hp1 q hq => ⟨fun hmin => ?_, ?_⟩⟩
  · rintro ⟨q, hqD, hq⟩
    by_contra hp1
    push Not at hp1
    set z : ℝ × (Fin m → ℝ) := (q.1, q.1 • q.2) with hz_def
    have hz1 : 0 < z.1 := (hmemD q).1 hqD
    have hzmin := hmin_on q hqD hq
    have hzne : z ≠ p := by
      intro h
      rw [h] at hz1
      linarith
    have hlt : ψ p < ψ z := by
      rcases (isMinOn_univ_iff.1 hp z).lt_or_eq with h | h
      · exact h
      · exact absurd (huniq z (isMinOn_univ_iff.2 fun x => h ▸ isMinOn_univ_iff.1 hp x)) hzne
    set θ : ℝ := z.1 / (2 * (z.1 - p.1)) with hθ
    have hden : 0 < 2 * (z.1 - p.1) := by linarith
    have hθpos : 0 < θ := div_pos hz1 hden
    have hθlt : θ < 1 := by
      rw [hθ, div_lt_one hden]
      linarith
    have hm1 : 0 < ((1 - θ) • z + θ • p).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hne : z.1 - p.1 ≠ 0 := by linarith
      have : (1 - θ) * z.1 + θ * p.1 = z.1 / 2 := by
        rw [hθ]
        field_simp
        ring
      rw [this]
      linarith
    have hconvlt := hconv.2 (Set.mem_univ z) (Set.mem_univ p) hzne (by linarith : 0 < 1 - θ)
      hθpos (by ring)
    have hle := hzmin _ ((hmemD _).2 hm1)
    simp only [smul_eq_mul] at hconvlt
    nlinarith
  · have hFq := hmin_on q hq hmin
    have hglob : IsMinOn ψ Set.univ (q.1, q.1 • q.2) := by
      refine isMinOn_univ_iff.2 fun x => le_trans (hFq p ((hmemD p).2 hp1)) ?_
      exact isMinOn_univ_iff.1 hp x
    have h := huniq _ hglob
    have h1 : q.1 = p.1 := by simpa using congrArg Prod.fst h
    have h2 : q.1 • q.2 = p.2 := by simpa using congrArg Prod.snd h
    refine Prod.ext h1 ?_
    simp only
    rw [← h2, h1, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
  · rintro rfl
    exact hstar hp1

end Proofs

/-- **The weights of the weighted least-squares dating criterion are positive.** Let $n$ and $s$
be natural numbers with $s \ge 1$, the number of sites, let $c > 0$ be real, and let the real
branch lengths satisfy $b_i \ge 0$ for $2 \le i \le 2n - 1$. Then for $2 \le i \le 2n - 1$ the
weight $w_i = 1/\hat\sigma_i^2$ of the criterion `wlsDatingCriterion`, with
$\hat\sigma_i^2 = (b_i + c/s)/s$, is positive; for $n \le 1$ there is no such $i$.

Source: T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97,
Eq. (4), which gives the variance estimates; their positivity is derived here. -/
theorem wlsDatingCriterion_weight_pos {n s : ℕ} {c : ℝ} {b : ℕ → ℝ} (hs : 0 < s) (hc : 0 < c)
    (hb : ∀ i ∈ Icc 2 (2 * n - 1), 0 ≤ b i) :
    ∀ i ∈ Icc 2 (2 * n - 1), 0 < ((b i + c / s) / s)⁻¹ :=
  fun i hi => weight_pos hs hc (hb i hi)

/-- **The weighted least-squares dating criterion has at most one minimizer with a positive
rate.** Let $n$ and $s \ge 1$ be natural numbers, $s$ the number of sites, let $c > 0$ be real,
and let the real branch lengths satisfy $b_i \ge 0$ for $2 \le i \le 2n - 1$. Let every node
$i \in \{2, \dots, 2n - 1\}$ have its parent $a(i)$ among the internal nodes $1, \dots, n - 1$,
let every internal node reach the root $1$ by iterating $a$, and let two tip dates differ, which
can happen only when $n \ge 2$. Let
$\varphi(\omega, t) = \sum_{i=2}^{2n-1} w_i (b_i - \omega (t_i - t_{a(i)}))^2$, with
$w_i = 1/\hat\sigma_i^2$ and $\hat\sigma_i^2 = (b_i + c/s)/s$, be the criterion
`wlsDatingCriterion` at the real rate $\omega$ and the real internal dates
$t = (t_1, \dots, t_{n-1})$; let $\psi(\omega, \beta)$ be the same criterion with rate $1$,
internal dates $\beta$ and tip dates $\omega t_i$; and let
$D = \{\omega > 0\} \times \mathbb R^{n-1}$. Then:

* $\varphi(\omega, t) = \psi(\omega, \omega t)$, so $\psi$ is the criterion in the variables
  $\beta_i = \omega t_i$;
* $\psi$ is strictly convex on $\mathbb R \times \mathbb R^{n-1}$ and has exactly one minimizer
  $(\omega^*, \beta^*)$;
* $(\omega, t) \mapsto (\omega, \omega t)$ is a bijection of $D$ onto itself;
* $\varphi$ has a minimizer on $D$ if and only if $\omega^* > 0$, and when $\omega^* > 0$ its
  minimizers on $D$ are exactly the point $(\omega^*, \beta^*/\omega^*)$.

Source: T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97,
Eq. (2b), which states that $\psi$ is a convex quadratic form with a unique minimum and that the
criterion therefore has a unique minimum. The conditions that two tip dates differ and that
$\omega^* > 0$ are derived here. -/
theorem wlsDatingCriterion_minimizer {n s : ℕ} {c : ℝ} {a : ℕ → ℕ} {b tip : ℕ → ℝ}
    (hs : 0 < s) (hc : 0 < c) (hb : ∀ i ∈ Icc 2 (2 * n - 1), 0 ≤ b i)
    (ha : ∀ i ∈ Icc 2 (2 * n - 1), a i ∈ Icc 1 (n - 1))
    (hroot : ∀ i ∈ Icc 1 (n - 1), ∃ k, a^[k] i = 1)
    (htip : ∃ i ∈ Icc n (2 * n - 1), ∃ j ∈ Icc n (2 * n - 1), tip i ≠ tip j) :
    let φ : ℝ × (Fin (n - 1) → ℝ) → ℝ := fun q => wlsDatingCriterion n s c a b tip q.1 q.2
    let ψ : ℝ × (Fin (n - 1) → ℝ) → ℝ := fun p =>
      wlsDatingCriterion n s c a b (fun i => p.1 * tip i) 1 p.2
    let D : Set (ℝ × (Fin (n - 1) → ℝ)) := Set.Ioi 0 ×ˢ Set.univ
    (∀ q, φ q = ψ (q.1, q.1 • q.2)) ∧
      StrictConvexOn ℝ Set.univ ψ ∧
      (∃! p, IsMinOn ψ Set.univ p) ∧
      Set.BijOn (fun q : ℝ × (Fin (n - 1) → ℝ) => (q.1, q.1 • q.2)) D D ∧
      ∀ p, IsMinOn ψ Set.univ p →
        ((∃ q ∈ D, IsMinOn φ D q) ↔ 0 < p.1) ∧
          (0 < p.1 → ∀ q ∈ D, (IsMinOn φ D q ↔ q = (p.1, p.1⁻¹ • p.2))) := by
  intro φ ψ D
  have hφ : ∀ q, φ q = ψ (q.1, q.1 • q.2) := fun q => criterion_eq_rescaled q.1 q.2
  have hconv : StrictConvexOn ℝ Set.univ ψ := strictConvexOn_rescaled hs hc hb ha hroot htip
  obtain ⟨p, hp⟩ := exists_isMinOn_rescaled (c := c) (b := b) hs hc hb ha hroot htip
  refine ⟨hφ, hconv, ⟨p, hp, fun q hq => hconv.eq_of_isMinOn hq hp (Set.mem_univ _)
    (Set.mem_univ _)⟩, ?_, fun p' hp' => transfer hφ hconv hp'⟩
  refine ⟨fun q hq => ?_, fun q hq q' hq' h => ?_, fun z hz => ?_⟩
  · simpa [D] using hq
  · simp only [D, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true] at hq hq'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← h1] at h2
    exact Prod.ext h1 (smul_right_injective _ hq.ne' h2)
  · simp only [D, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true] at hz
    refine ⟨(z.1, z.1⁻¹ • z.2), by simpa [D] using hz, ?_⟩
    simp [smul_smul, mul_inv_cancel₀ hz.ne']

/-- **The weighted least-squares dating criterion need not be convex.** Take the tree with root
$1$ and tips $2$ and $3$ dated $0$ and $1$, both branch lengths $2$, a natural number $s \ge 1$ of
sites and a real $c > 0$. Its criterion `wlsDatingCriterion`, at the real rate $\omega$ and the
real internal date $t_1$, is
$\varphi(\omega, t_1) = w (2 - \omega (0 - t_1))^2 + w (2 - \omega (1 - t_1))^2$, with the common
weight $w = 1/\hat\sigma^2$ and $\hat\sigma^2 = (2 + c/s)/s$. It is not convex on
$\{\omega > 0\} \times \mathbb R$: $\varphi = w$ at $(1, -2)$ and $\varphi = 4w$ at $(2, -1)$, but
$\varphi = 3.125\,w > 2.5\,w$ at their midpoint.

Source: T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97,
Eq. (2); the example is not from the source. -/
theorem not_convexOn_wlsDatingCriterion {s : ℕ} {c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ¬ConvexOn ℝ (Set.Ioi 0 ×ˢ Set.univ) fun q : ℝ × (Fin 1 → ℝ) =>
      wlsDatingCriterion 2 s c (fun _ => 1) (fun _ => 2) (fun i => if i = 2 then 0 else 1)
        q.1 q.2 := by
  intro hconv
  have hw := weight_pos hs hc (x := 2) (by norm_num)
  set w : ℝ := ((2 + c / s) / s)⁻¹
  have hIcc : Icc 2 (2 * 2 - 1) = {2, 3} := by decide
  have heval : ∀ ω t : ℝ, wlsDatingCriterion 2 s c (fun _ => 1) (fun _ => 2)
      (fun i => if i = 2 then 0 else 1) ω (fun _ => t) =
        w * (2 - ω * (0 - t)) ^ 2 + w * (2 - ω * (1 - t)) ^ 2 := by
    intro ω t
    rw [wlsDatingCriterion_eq, hIcc, sum_pair (by norm_num)]
    simp [dateOf, w]
  have hx : (((1 : ℝ), fun _ => (-2 : ℝ)) : ℝ × (Fin 1 → ℝ)) ∈
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 1 → ℝ))) := by simp
  have hy : (((2 : ℝ), fun _ => (-1 : ℝ)) : ℝ × (Fin 1 → ℝ)) ∈
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 1 → ℝ))) := by simp
  have h := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (((1 : ℝ), fun _ => (-2 : ℝ)) : ℝ × (Fin 1 → ℝ)) +
      (1 / 2 : ℝ) • (((2 : ℝ), fun _ => (-1 : ℝ)) : ℝ × (Fin 1 → ℝ)) =
        (((3 / 2 : ℝ), fun _ => (-3 / 2 : ℝ)) : ℝ × (Fin 1 → ℝ)) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      norm_num
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
  simp only [hmid, smul_eq_mul] at h
  rw [heval, heval, heval] at h
  nlinarith

/-- **With contemporaneous tips the rate is not identifiable.** Let $n$ and $s$ be natural
numbers, $s$ the number of sites, and let
$\varphi(\omega, t) = \sum_{i=2}^{2n-1} w_i (b_i - \omega (t_i - t_{a(i)}))^2$, with
$w_i = 1/\hat\sigma_i^2$ and $\hat\sigma_i^2 = (b_i + c/s)/s$, be the criterion
`wlsDatingCriterion` for real branch lengths $b_i$, a real $c$, the real rate $\omega$ and the real
internal dates $t = (t_1, \dots, t_{n-1})$. If every node $i \in \{2, \dots, 2n - 1\}$ has its
parent $a(i)$ among the internal nodes $1, \dots, n - 1$ and every tip has the same date $t_0$,
then for every rate $\omega$, internal dates $t$ and rate $\omega' \ne 0$ there are internal
dates $t'$ with $\varphi(\omega', t') = \varphi(\omega, t)$, namely
$t'_i = (\omega t_i + (\omega' - \omega) t_0)/\omega'$; and for every minimizer of $\varphi$
over $\omega > 0$ and every rate $\omega' > 0$ there is a minimizer of $\varphi$ over
$\omega > 0$ with rate $\omega'$.

Source: T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97,
Eq. (2); the statement is not from the source. -/
theorem wlsDatingCriterion_not_identifiable {n s : ℕ} {c : ℝ} {a : ℕ → ℕ} {b tip : ℕ → ℝ}
    {t₀ : ℝ} (ha : ∀ i ∈ Icc 2 (2 * n - 1), a i ∈ Icc 1 (n - 1))
    (htip : ∀ i ∈ Icc n (2 * n - 1), tip i = t₀) :
    (∀ (ω : ℝ) (t : Fin (n - 1) → ℝ) (ω' : ℝ), ω' ≠ 0 → ∃ t' : Fin (n - 1) → ℝ,
      wlsDatingCriterion n s c a b tip ω' t' = wlsDatingCriterion n s c a b tip ω t) ∧
      ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin (n - 1) → ℝ)),
        IsMinOn (fun q : ℝ × (Fin (n - 1) → ℝ) => wlsDatingCriterion n s c a b tip q.1 q.2)
          (Set.Ioi 0 ×ˢ Set.univ) q →
        ∀ ω' > 0, ∃ t' : Fin (n - 1) → ℝ,
          IsMinOn (fun q : ℝ × (Fin (n - 1) → ℝ) => wlsDatingCriterion n s c a b tip q.1 q.2)
            (Set.Ioi 0 ×ˢ Set.univ) (ω', t') := by
  have key : ∀ (ω : ℝ) (t : Fin (n - 1) → ℝ) (ω' : ℝ), ω' ≠ 0 →
      wlsDatingCriterion n s c a b tip ω'
          (fun m => (ω * t m + (ω' - ω) * t₀) / ω') =
        wlsDatingCriterion n s c a b tip ω t := by
    intro ω t ω' hω'
    rw [wlsDatingCriterion_eq, wlsDatingCriterion_eq]
    refine sum_congr rfl fun i hi => ?_
    have hai := ha i hi
    simp only [mem_Icc] at hi hai
    have hai' : 1 ≤ a i ∧ a i < n := by omega
    congr 2
    by_cases hint : 1 ≤ i ∧ i < n
    · simp only [dateOf, hai', hint, and_self, ↓reduceDIte]
      field_simp
      ring
    · have hti := htip i (by simp only [mem_Icc]; omega)
      simp only [dateOf, hai', hint, and_self, ↓reduceDIte, hti]
      field_simp
      ring
  refine ⟨fun ω t ω' hω' => ⟨_, key ω t ω' hω'⟩, fun q hq hmin ω' hω' =>
    ⟨fun m => (q.1 * q.2 m + (ω' - q.1) * t₀) / ω', ?_⟩⟩
  refine isMinOn_iff.2 fun z hz => ?_
  rw [key q.1 q.2 ω' hω'.ne']
  exact isMinOn_iff.1 hmin z hz

/-- **Uncorrelated violations of the clock keep a Gaussian model.** Let $s \ge 1$ be a natural
number, the number of sites of the alignment, and let $\omega \ge 0$, $\xi$ and $\Delta \ge 0$ be
real. Let a branch span the time $\Delta$, let its rate $R$ be $\mathcal N(\omega, \xi^2)$, and
let the noise $E$ be $\mathcal N(0, \omega \Delta / s)$, independent of $R$. Then the branch length
$R \Delta + E$ is $\mathcal N(\omega \Delta, \xi^2 \Delta^2 + \omega \Delta / s)$, and for
$\omega > 0$ its variance $\xi^2 \Delta^2 + \omega \Delta / s$ increases strictly with
$\Delta \ge 0$. Here $\mathcal N(m, 0)$ is the point mass at $m$.

Source: T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97, the
paragraph after Eq. (4). -/
theorem hasLaw_relaxedClock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R E : Ω → ℝ}
    {ω ξ Δ : ℝ} {s : ℕ} (hω : 0 ≤ ω) (hΔ : 0 ≤ Δ) (hs : 0 < s)
    (hR : HasLaw R (gaussianReal ω (ξ ^ 2).toNNReal) P)
    (hE : HasLaw E (gaussianReal 0 (ω * Δ / s).toNNReal) P) (hRE : IndepFun R E P) :
    HasLaw (fun x => R x * Δ + E x)
        (gaussianReal (ω * Δ) (ξ ^ 2 * Δ ^ 2 + ω * Δ / s).toNNReal) P ∧
      (0 < ω → StrictMonoOn (fun Δ : ℝ => ξ ^ 2 * Δ ^ 2 + ω * Δ / s) (Set.Ici 0)) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hmul : HasLaw (fun x => Δ * R x)
      (gaussianReal (Δ * ω) (.mk (Δ ^ 2) (sq_nonneg _) * (ξ ^ 2).toNNReal)) P := by
    have h := HasLaw.fun_comp (Y := fun y : ℝ => Δ * y) (ν := gaussianReal (Δ * ω)
      (.mk (Δ ^ 2) (sq_nonneg _) * (ξ ^ 2).toNNReal)) ⟨by fun_prop, gaussianReal_map_const_mul Δ⟩ hR
    exact h
  have hind : IndepFun (fun x => Δ * R x) E P :=
    hRE.comp (φ := fun y : ℝ => Δ * y) (ψ := id) (by fun_prop) measurable_id
  refine ⟨⟨by fun_prop, ?_⟩, fun hω' x hx y hy hxy => ?_⟩
  · have h := gaussianReal_add_gaussianReal_of_indepFun hind hmul hE
    have hfun : (fun x => R x * Δ + E x) = (fun x => Δ * R x) + E := by
      funext x
      simp [mul_comm]
    rw [hfun, h]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal',
        max_eq_left (sq_nonneg ξ), max_eq_left (by positivity : 0 ≤ ω * Δ / s),
        max_eq_left (by positivity : 0 ≤ ξ ^ 2 * Δ ^ 2 + ω * Δ / s)]
      ring
  · simp only [Set.mem_Ici] at hx hy
    have h1 : ξ ^ 2 * x ^ 2 ≤ ξ ^ 2 * y ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le 2) (sq_nonneg ξ)
    have h2 : ω * x / s < ω * y / s :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hω') hsR
    simp only
    linarith

end Domains.Biology.Phylogenetics.LeastSquaresDating

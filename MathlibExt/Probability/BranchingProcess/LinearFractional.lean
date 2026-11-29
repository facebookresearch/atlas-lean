/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.Genealogy
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath

import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeWhile
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# One ancestor's family in a linear-fractional Galton–Watson tree

The `(p, r)`-*linear-fractional* law on `ℕ` (`linearFractional`) has `P(ξ = 0) = 1 - r` and
`P(ξ = k) = r p (1 - p) ^ (k - 1)` for `k ≥ 1`, with `0 < p < 1`, `0 ≤ r ≤ 1`, and mean
`m = r / p` (a standard fact this file does not state); we assume `p ≠ r`. Lambert and Popovic
embed an infinitely old Galton–Watson population in the plane and call *coalescent point process*
the sequence `(H_i)_{i ≥ 1}`, where `H_i` is the number of generations back to the most recent
common ancestor of the `i - 1`-th and the `i`-th tip of the present generation. For a
linear-fractional offspring law they show that the `H_i` are i.i.d. with
`P(H > n) = (r - p) / ((1 - p) m ^ n - (1 - r))`, and Cardona-Tobón and Palau that, when each tip
is kept independently with probability `y`, the depths `H_{y,i}` between consecutive kept tips are
i.i.d. with `P(H_y > n) = (r - p) / (y (1 - p) m ^ n - (y (1 - p) - (r - p)))`. For a depth `T`,
the tips `0, …, N_T - 1`, where `N_T = min {i ≥ 1 | H_i > T}`, are those descending from one
ancestor `T` generations back; their tree has the node depths `[T, H₁, …, H_{N_T - 1}]`.

This file formalises the finite-tree part of these results: the law of the family of one ancestor
at depth `T`. Through the law `genealogy ν keep T` of the node depths of the kept tips of
generation `T` of a planar Galton–Watson tree started from one individual (`Genealogy.lean`), with
tips kept independently with probability `y` (`keep true = y`; `y = 1` keeps them all), it shows
that this family, given that a tip is kept, has the law of the first stopped block
`[T, H₁, …, H_{N_T - 1}]` of a coalescent point process of i.i.d. branch lengths with the tail
`cppTail p r y` (whatever their probability space), and it derives the likelihoods of the reduced
tree, the law of `N_T`, the product law given `N_T` and the tail of the sampled depths. The i.i.d.
property of the sequence `(H_i)` of the infinitely old population, and of its thinned sequence
`(H_{y,i})`, is not formalised here. This file writes the rational expression of the tails
`cppTail p r y n`. It need not be a tail outside `0 < p < 1`, `0 ≤ r ≤ 1`, `p ≠ r` and
`0 ≤ y ≤ 1`; when the population is not sterile and the tips are kept with positive probability
(`0 < r`, `0 < y`), it is the tail of the i.i.d. branch lengths whose coalescent point process,
stopped at depth `T`, has the law of the genealogy of the kept tips of one ancestor's tree given
that a tip is kept (`toReal_genealogy_linearFractional_div`,
`toReal_genealogy_linearFractional_div_eq_measure`); for `y = 1` it is the expression of the tail
of `H` (`cppTail_one`).

## Main definitions

* `linearFractional p r`: the `(p, r)`-linear-fractional law, as a `PMF ℕ`.
* `cppTail p r y n`: the rational expression
  `(r - p) / (y (1 - p) m ^ n - (y (1 - p) - (r - p)))`, the tail `P(H_y > n)` for `0 < p < 1`,
  `0 < r ≤ 1`, `p ≠ r` and `0 < y ≤ 1`; it is `0` for `p = r`.
* `cppTreeProb F T τ`: `F T ∏ (F (x_i - 1) - F x_i)` for `τ = [T, x₁, …, x_{n-1}]` with every
  `x_i ∈ [1, T]`, and `0` otherwise; when `F` is the tail of i.i.d. branch lengths `H`, the
  probability `P(H > T) ∏ P(H = x_i)` that the coalescent point process stopped at depth `T` has
  the node depths `τ` (`measure_cppTree_eq`).

## Main results

* `genealogy_linearFractional`: the law of the genealogy of the kept tips of generation `T`: it is
  empty with probability `1 - s_T`, where `s_T = y m ^ T cppTail p r y T`, and it is `τ ≠ []` with
  probability `s_T * cppTreeProb (cppTail p r y) T τ`.
* `toReal_genealogy_linearFractional_div`, `toReal_genealogy_linearFractional_div_eq_measure`:
  for `0 < r` and `0 < y`, given that a tip is kept, the genealogy of one ancestor's family has the
  law of the first stopped block of the coalescent point process of i.i.d. branch lengths with tail
  `cppTail p r y`: `P(𝐓 = τ) = P(H > T) ∏ P(H = x_i)` (Cardona-Tobón–Palau, Lemmas 2.2 and 2.4,
  and the finite-tree part of Proposition 2.1 and Lemma 2.3); `measure_cppTree_eq` computes that
  probability for independent branch lengths.
* `map_length_genealogy_linearFractional`, `toReal_map_length_genealogy_linearFractional_div`:
  the law of the number of kept tips `N_T`; for `0 < r` and `0 < y`, given `N_T ≥ 1` it is
  geometric with failure probability `P(H ≤ T)`.
* `toReal_genealogy_linearFractional_div_length`: for `0 < r` and `0 < y`, given `N_T = n`, the
  tree has probability `P(𝐓 = τ | N_T = n) = ∏ᵢ (P(H = xᵢ) / P(H ≤ T))`, the product form of i.i.d.
  node depths with the law of `H` given `H ≤ T`.
* `cppTail_eq_sampled`: the expression `cppTail p r y` has the algebraic shape of `cppTail p r 1`
  with `p_y = 1 - y (1 - p)` and `r_y = 1 - y (1 - p) + r - p` in place of `p`, `r`, and `m` kept.
* `law_linearFractional`: the generation sizes `Z_T` are again linear fractional.
* `law_linearFractional_real_eq_prob`: the one-time marginals of the birth–death embedding
  (Cardona-Tobón–Palau, Lemma 3.1): for `0 < r`, `Z_n` started from one individual has Kendall's
  law at time `n` of the linear birth–death process with rates
  `λ = (1 - p) (log p - log r) / (p - r)` and `μ = (1 - r) (log p - log r) / (p - r)`. That
  `(Z_n)` is the integer-time skeleton of that process is not formalised here.

## Implementation notes

The infinitely old planar population, which needs a path space carrying infinitely many
independent offspring numbers, is not constructed: as `GaltonWatson.law` describes a
Galton–Watson process by its generation laws, `genealogy` describes the tree of one ancestor by
the law of its node depths, built by the branching property at the root. So the statements are
about one ancestor's family and its first stopped block, not about the sequence `(H_i)` of the
whole population, whose i.i.d. property (before and after thinning) would need that construction
and the identification of the families of consecutive ancestors as independent copies of one
ancestor's family conditioned to have a kept tip. The proof is by induction on `T`: the root has
`ξ ∼ linearFractional p r` children, of which a binomial number survive to have kept tips;
that number is again linear fractional, and concatenating its independent geometric blocks of
branch lengths at most `T`, separated by `T + 1`, gives the geometric block at depth `T + 1`.

The conditional statements assume `0 < r` and `0 < y`, so that a tip is kept with positive
probability; for `r = 0` every individual is sterile and `genealogy_linearFractional` gives
probability `1` to the empty genealogy at every depth `T ≥ 1`, and so it does for `y = 0` at every
depth. Only the one-time marginals of the birth–death embedding, from one individual, are
stated: `MathlibExt.Probability.LinearBirthDeath` describes the birth–death process by Kendall's
laws from one individual, with no transition laws from other sizes and no joint laws at several
times, which identifying the processes at integer times would need.

## References

* A. Lambert and L. Popovic, *The coalescent point process of branching trees*, Ann. Appl.
  Probab. 23 (2013), 99–144, Proposition 5.1.
* N. Cardona-Tobón and S. Palau, *The coalescent of a sample from a linear-fractional branching
  process*, Theoretical Population Biology 171 (2026), 22–28; numbering as in arXiv:2506.17470v1:
  Proposition 2.1, Lemmas 2.2, 2.3, 2.4 and 3.1.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), ch. I and ch. III, §6.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.GaltonWatson

variable {p r y : ℝ}

/-! ### The linear-fractional law -/

/-- The masses of the `(p, r)`-linear-fractional law: `1 - r` at `0` and `r p (1 - p) ^ (k - 1)`
at `k ≥ 1`. -/
noncomputable def linearFractionalMass (p r : ℝ) : ℕ → ℝ
  | 0 => 1 - r
  | k + 1 => r * p * (1 - p) ^ k

/-- For `0 < p ≤ 1` the linear-fractional masses sum to `1`: `1 - r + r p ∑ (1 - p) ^ k = 1`. -/
theorem hasSum_linearFractionalMass (hp : 0 < p) (hp1 : p ≤ 1) (r : ℝ) :
    HasSum (linearFractionalMass p r) 1 := by
  have hg := (hasSum_geometric_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - p)
    (by linarith : 1 - p < 1)).mul_left (r * p)
  have h0 : (1 : ℝ) - ∑ i ∈ Finset.range 1, linearFractionalMass p r i =
      r * p * (1 - (1 - p))⁻¹ := by
    simp only [Finset.range_one, Finset.sum_singleton, linearFractionalMass, sub_sub_cancel]
    field_simp
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [h0]
  exact hg

/-- The linear-fractional masses are nonnegative for `0 ≤ p ≤ 1` and `0 ≤ r ≤ 1`. -/
theorem linearFractionalMass_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) : 0 ≤ linearFractionalMass p r k := by
  cases k with
  | zero => simp only [linearFractionalMass]; linarith
  | succ k =>
    simp only [linearFractionalMass]
    exact mul_nonneg (mul_nonneg hr hp) (pow_nonneg (by linarith) k)

/-- The `(p, r)`-**linear-fractional law** on `ℕ`: `P(ξ = 0) = 1 - r` and
`P(ξ = k) = r p (1 - p) ^ (k - 1)` for `k ≥ 1`, a mixture of a point mass at `0` and a geometric
law on `{1, 2, …}`. Defined for `0 < p ≤ 1` and `0 ≤ r ≤ 1`; for other parameters it is the point
mass at `0` (`linearFractional_apply` gives the masses). Its generating function
`1 - r + r p s / (1 - (1 - p) s)` on `[0, 1]` and its mean `r / p` are standard facts that this
definition does not state. -/
noncomputable def linearFractional (p r : ℝ) : PMF ℕ :=
  if h : 0 < p ∧ p ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 then
    ⟨fun k => ENNReal.ofReal (linearFractionalMass p r k), by
      have hs := hasSum_linearFractionalMass h.1 h.2.1 r
      have h' := ENNReal.ofReal_tsum_of_nonneg
        (linearFractionalMass_nonneg h.1.le h.2.1 h.2.2.1 h.2.2.2) hs.summable
      rw [hs.tsum_eq, ENNReal.ofReal_one] at h'
      exact h' ▸ CompleteLattice.summable.hasSum⟩
  else PMF.pure 0

/-- For `0 < p ≤ 1` and `0 ≤ r ≤ 1`, the linear-fractional law gives `k` the mass
`linearFractionalMass p r k`. -/
theorem linearFractional_apply (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    linearFractional p r k = ENNReal.ofReal (linearFractionalMass p r k) :=
  (congrArg (fun q : PMF ℕ => q k)
    (dite_eq_left (⟨hp, hp1, hr, hr1⟩ : 0 < p ∧ p ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1))).trans rfl

/-! ### The coalescent point process -/

/-- The rational expression `(r - p) / (y (1 - p) m ^ n - (y (1 - p) - (r - p)))`, `m = r / p`,
with Lean's division (`x / 0 = 0`). For `0 < p < 1`, `0 ≤ r ≤ 1`, `p ≠ r` and `0 ≤ y ≤ 1` its
denominator is nonzero, and it is nonnegative, nonincreasing in `n`, at most `1` and `1` at
`n = 0`: facts that this definition does not state, which the proofs of this file use. When
moreover `0 < r` and `0 < y`, it is the tail `P(H_y > n)` of the i.i.d. branch lengths whose
coalescent point process, stopped at depth `T`, has the law of the genealogy of the kept tips of a
`(p, r)`-linear-fractional Galton–Watson tree whose tips are kept independently with probability
`y`, given that a tip is kept (`toReal_genealogy_linearFractional_div`,
`toReal_genealogy_linearFractional_div_eq_measure`); for `y = 1` (every tip kept) it is
`(r - p) / ((1 - p) m ^ n - (1 - r))` (`cppTail_one`). It need not be a tail for other
parameters: for `p = r` (the critical case) it is `0` for every `n`. -/
noncomputable def cppTail (p r y : ℝ) (n : ℕ) : ℝ :=
  (r - p) / (y * (1 - p) * (r / p) ^ n - (y * (1 - p) - (r - p)))

/-- `F T * ∏ (F (x_i - 1) - F x_i)` for a list `τ = [T, x₁, …, x_{n-1}]` with every `x_i ∈ [1, T]`,
and `0` for every other list. When `F n = P(H > n)` is the tail of independent branch lengths
`H₁, H₂, …`, this is `P(H > T) ∏ P(H = x_i)`, the probability that the coalescent point process
stopped at `N_T = min {i ≥ 1 | H_i > T}`, whose tree has the node depths
`[T, H₁, …, H_{N_T - 1}]`, has the node depths `τ` (`measure_cppTree_eq`). -/
noncomputable def cppTreeProb (F : ℕ → ℝ) (T : ℕ) : List ℕ → ℝ
  | [] => 0
  | h :: xs =>
    if h = T ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T then F T * (xs.map fun x => F (x - 1) - F x).prod else 0

/-- With every tip kept (`y = 1`) the expression is `(r - p) / ((1 - p) m ^ n - (1 - r))`,
`m = r / p`, for all real `p`, `r`; for `0 < p < 1`, `0 < r ≤ 1` and `p ≠ r` it is the tail
`P(H > n)` of the branch lengths of the coalescent point process (`cppTail`). -/
theorem cppTail_one (p r : ℝ) (n : ℕ) :
    cppTail p r 1 n = (r - p) / ((1 - p) * (r / p) ^ n - (1 - r)) := by
  rw [cppTail]
  ring_nf

/-! #### Algebra of the tail -/

/-- The denominator of `cppTail`. -/
private noncomputable def den (p r y : ℝ) (n : ℕ) : ℝ :=
  y * (1 - p) * (r / p) ^ n - (y * (1 - p) - (r - p))

private lemma cppTail_eq (n : ℕ) : cppTail p r y n = (r - p) / den p r y n := rfl

/-- `m ^ n - 1` has the sign of `m - 1`, that is of `r - p`. -/
private lemma sign_pow_sub_one (hp : 0 < p) (hr : 0 ≤ r) (hpr : p ≠ r) (n : ℕ) :
    0 ≤ (r - p) * ((r / p) ^ n - 1) := by
  rcases lt_or_gt_of_ne hpr with h | h
  · have : 1 ≤ r / p := by rw [le_div_iff₀ hp]; linarith
    exact mul_nonneg (by linarith) (by linarith [one_le_pow₀ this (n := n)])
  · have h0 : 0 ≤ r / p := div_nonneg hr hp.le
    have : r / p ≤ 1 := by rw [div_le_iff₀ hp]; linarith
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [pow_le_one₀ h0 this (n := n)])

/-- The denominator has the sign of `r - p`. -/
private lemma den_mul_pos (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hpr : p ≠ r) (hy : 0 ≤ y)
    (n : ℕ) : 0 < (r - p) * den p r y n := by
  have hc : 0 < (r - p) ^ 2 := by
    have : r - p ≠ 0 := sub_ne_zero.2 hpr.symm
    positivity
  have ha : 0 ≤ y * (1 - p) := mul_nonneg hy (by linarith)
  have := mul_nonneg ha (sign_pow_sub_one hp hr hpr n)
  have e : (r - p) * den p r y n = y * (1 - p) * ((r - p) * ((r / p) ^ n - 1)) + (r - p) ^ 2 := by
    rw [den]; ring
  linarith

private lemma den_ne_zero (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hpr : p ≠ r) (hy : 0 ≤ y)
    (n : ℕ) : den p r y n ≠ 0 := by
  intro h
  have := den_mul_pos hp hp1 hr hpr hy n
  rw [h, mul_zero] at this
  exact lt_irrefl 0 this

section Algebra

variable (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hpr : p ≠ r) (hy : 0 ≤ y)

include hp hp1 hr hpr hy

private lemma cppTail_pos (n : ℕ) : 0 < cppTail p r y n := by
  have h := den_mul_pos hp hp1 hr hpr hy n
  have hc : r - p ≠ 0 := sub_ne_zero.2 hpr.symm
  rw [cppTail_eq, show (r - p) / den p r y n = (r - p) ^ 2 / ((r - p) * den p r y n) by
    field_simp [den_ne_zero hp hp1 hr hpr hy n]]
  positivity

omit hp hp1 hr hy in
private lemma cppTail_zero : cppTail p r y 0 = 1 := by
  have hc : r - p ≠ 0 := sub_ne_zero.2 hpr.symm
  rw [cppTail]
  simp only [pow_zero, mul_one, sub_sub_cancel]
  exact div_self hc

/-- The survival factor `P(K ≥ 1) = y m ^ T P(H > T)` relates the denominators of two consecutive
depths: `(p + (1 - p) s_T) den_T = p den_{T+1}`. -/
private lemma den_succ (T : ℕ) :
    (1 - (1 - p) * (1 - y * (r / p) ^ T * cppTail p r y T)) * den p r y T =
      p * den p r y (T + 1) := by
  have hd := den_ne_zero hp hp1 hr hpr hy T
  rw [cppTail_eq]
  generalize hD : den p r y T = D at hd ⊢
  field_simp
  rw [← hD]
  simp only [den]
  have hm : r = p * (r / p) := by field_simp
  generalize r / p = m at *
  subst hm
  ring

private lemma cppTail_sub_succ (T : ℕ) :
    cppTail p r y T - cppTail p r y (T + 1) =
      y * (1 - p) * (r / p) ^ T * (r - p) ^ 2 / (p * den p r y T * den p r y (T + 1)) := by
  have hd := den_ne_zero hp hp1 hr hpr hy T
  have hd1 := den_ne_zero hp hp1 hr hpr hy (T + 1)
  rw [cppTail_eq, cppTail_eq]
  generalize hD : den p r y T = D at hd ⊢
  generalize hD1 : den p r y (T + 1) = D1 at hd1 ⊢
  rw [div_sub_div _ _ hd hd1, div_eq_div_iff (mul_ne_zero hd hd1)
    (mul_ne_zero (mul_ne_zero hp.ne' hd) hd1)]
  rw [← hD, ← hD1]
  simp only [den]
  have hm : r = p * (r / p) := by field_simp
  generalize r / p = m at *
  subst hm
  ring

private lemma cppTail_succ_le (T : ℕ) : cppTail p r y (T + 1) ≤ cppTail p r y T := by
  have h := cppTail_sub_succ hp hp1 hr hpr hy T
  have hprod : 0 < den p r y T * den p r y (T + 1) := by
    have := mul_pos (den_mul_pos hp hp1 hr hpr hy T) (den_mul_pos hp hp1 hr hpr hy (T + 1))
    have e : (r - p) * den p r y T * ((r - p) * den p r y (T + 1)) =
        (r - p) ^ 2 * (den p r y T * den p r y (T + 1)) := by ring
    rw [e] at this
    exact pos_of_mul_pos_right this (sq_nonneg _)
  have : 0 ≤ y * (1 - p) * (r / p) ^ T * (r - p) ^ 2 / (p * den p r y T * den p r y (T + 1)) := by
    apply div_nonneg
    · have : 0 ≤ r / p := div_nonneg hr hp.le
      have : 0 ≤ 1 - p := by linarith
      positivity
    · rw [mul_assoc]; exact (mul_pos hp hprod).le
  linarith

private lemma survival_nonneg (T : ℕ) : 0 ≤ y * (r / p) ^ T * cppTail p r y T := by
  have := cppTail_pos hp hp1 hr hpr hy T
  have : 0 ≤ r / p := div_nonneg hr hp.le
  positivity

private lemma survival_le_one (hr1 : r ≤ 1) (hy1 : y ≤ 1) (T : ℕ) :
    y * (r / p) ^ T * cppTail p r y T ≤ 1 := by
  have h := den_mul_pos hp hp1 hr hpr hy T
  have hd := den_ne_zero hp hp1 hr hpr hy T
  have hs := sign_pow_sub_one hp hr hpr T
  -- `(r - p) (den_T - y m^T (r - p)) = y (1 - r) (r - p) (m^T - 1) + (r - p)^2 (1 - y) ≥ 0`
  have key : 0 ≤ (r - p) * (den p r y T - y * (r / p) ^ T * (r - p)) := by
    have e : (r - p) * (den p r y T - y * (r / p) ^ T * (r - p)) =
        y * (1 - r) * ((r - p) * ((r / p) ^ T - 1)) + (r - p) ^ 2 * (1 - y) := by
      simp only [den]; ring
    rw [e]
    have : 0 ≤ 1 - r := by linarith
    have : 0 ≤ 1 - y := by linarith
    positivity
  rw [cppTail_eq, ← sub_nonneg]
  have e2 : 1 - y * (r / p) ^ T * ((r - p) / den p r y T) =
      (r - p) * (den p r y T - y * (r / p) ^ T * (r - p)) / ((r - p) * den p r y T) := by
    have hc : r - p ≠ 0 := sub_ne_zero.2 hpr.symm
    field_simp
  rw [e2]
  exact div_nonneg key h.le

/-- `p + (1 - p) s_T = p den_{T+1} / den_T`. -/
private lemma one_sub_mul_eq (T : ℕ) :
    1 - (1 - p) * (1 - y * (r / p) ^ T * cppTail p r y T) =
      p * den p r y (T + 1) / den p r y T := by
  rw [eq_div_iff (den_ne_zero hp hp1 hr hpr hy T)]
  exact den_succ hp hp1 hr hpr hy T

/-- The ratio of a geometric number of surviving subtrees: `(1 - p) s_T P(H > T) / (p + (1 - p) s_T)
= P(H = T + 1)`. -/
private lemma identity_ratio (T : ℕ) :
    (1 - p) * (y * (r / p) ^ T * cppTail p r y T * cppTail p r y T) /
        (1 - (1 - p) * (1 - y * (r / p) ^ T * cppTail p r y T)) =
      cppTail p r y T - cppTail p r y (T + 1) := by
  rw [one_sub_mul_eq hp hp1 hr hpr hy, cppTail_sub_succ hp hp1 hr hpr hy, cppTail_eq]
  have hd := den_ne_zero hp hp1 hr hpr hy T
  have hd1 := den_ne_zero hp hp1 hr hpr hy (T + 1)
  generalize den p r y T = D at hd ⊢
  generalize den p r y (T + 1) = D1 at hd1 ⊢
  field_simp

/-- The first surviving subtree: `r p s_T P(H > T) / (p + (1 - p) s_T) ^ 2 = s_{T+1} P(H > T + 1)`.
-/
private lemma identity_first (T : ℕ) :
    r * p * (y * (r / p) ^ T * cppTail p r y T * cppTail p r y T) /
        (1 - (1 - p) * (1 - y * (r / p) ^ T * cppTail p r y T)) ^ 2 =
      y * (r / p) ^ (T + 1) * cppTail p r y (T + 1) * cppTail p r y (T + 1) := by
  rw [one_sub_mul_eq hp hp1 hr hpr hy, cppTail_eq, cppTail_eq]
  have hd := den_ne_zero hp hp1 hr hpr hy T
  have hd1 := den_ne_zero hp hp1 hr hpr hy (T + 1)
  generalize den p r y T = D at hd ⊢
  generalize den p r y (T + 1) = D1 at hd1 ⊢
  have hm : r = p * (r / p) := by field_simp
  generalize r / p = m at *
  subst hm
  field_simp
  ring

/-- No surviving subtree: `1 - r + r p (1 - s_T) / (p + (1 - p) s_T) = 1 - s_{T+1}`. -/
private lemma identity_extinct (T : ℕ) :
    1 - r + r * p * (1 - y * (r / p) ^ T * cppTail p r y T) /
        (1 - (1 - p) * (1 - y * (r / p) ^ T * cppTail p r y T)) =
      1 - y * (r / p) ^ (T + 1) * cppTail p r y (T + 1) := by
  rw [one_sub_mul_eq hp hp1 hr hpr hy, cppTail_eq, cppTail_eq]
  have hd := den_ne_zero hp hp1 hr hpr hy T
  have hd1 := den_ne_zero hp hp1 hr hpr hy (T + 1)
  have hD : den p r y T = y * (1 - p) * (r / p) ^ T - (y * (1 - p) - (r - p)) := rfl
  have hD1 : den p r y (T + 1) = y * (1 - p) * (r / p) ^ T * (r / p) - (y * (1 - p) - (r - p)) := by
    rw [den, pow_succ]; ring
  generalize den p r y T = D at hd hD ⊢
  generalize den p r y (T + 1) = D1 at hd1 hD1 ⊢
  have hm : r = p * (r / p) := by field_simp
  generalize r / p = m at *
  subst hm
  field_simp
  rw [hD, hD1]
  ring

/-- `j + 1` surviving subtrees:
`r p (1 - p) ^ j (s_T P(H > T)) ^ (j + 1) / (p + (1 - p) s_T) ^ (j + 2)
= s_{T+1} P(H > T + 1) P(H = T + 1) ^ j`. -/
private lemma identity_block (T j : ℕ) :
    r * p * (1 - p) ^ j / (1 - (1 - p) * (1 - y * (r / p) ^ T * cppTail p r y T)) ^ (j + 2) *
        (y * (r / p) ^ T * cppTail p r y T * cppTail p r y T) ^ (j + 1) =
      y * (r / p) ^ (T + 1) * cppTail p r y (T + 1) * cppTail p r y (T + 1) *
        (cppTail p r y T - cppTail p r y (T + 1)) ^ j := by
  rw [← identity_first hp hp1 hr hpr hy, ← identity_ratio hp hp1 hr hpr hy]
  have hD : 1 - (1 - p) * (1 - y * (r / p) ^ T * cppTail p r y T) ≠ 0 := by
    rw [one_sub_mul_eq hp hp1 hr hpr hy]
    exact div_ne_zero (mul_ne_zero hp.ne' (den_ne_zero hp hp1 hr hpr hy _))
      (den_ne_zero hp hp1 hr hpr hy _)
  generalize 1 - (1 - p) * (1 - y * (r / p) ^ T * cppTail p r y T) = D at hD ⊢
  generalize y * (r / p) ^ T * cppTail p r y T * cppTail p r y T = σ
  rw [div_pow, mul_pow]
  field_simp
  ring

end Algebra

/-! #### Series of the linear-fractional law -/

/-- `∑_k P(ξ = k) e ^ k = 1 - r + r p e / (1 - (1 - p) e)`: the generating function. -/
private lemma hasSum_linearFractionalMass_pow (hp : 0 < p) (hp1 : p ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (he1 : e ≤ 1) :
    HasSum (fun k => linearFractionalMass p r k * (k.choose 0 : ℝ) * e ^ (k - 0))
      (1 - r + r * p * e / (1 - (1 - p) * e)) := by
  have hq : 0 ≤ (1 - p) * e := mul_nonneg (by linarith) he
  have hq1 : (1 - p) * e < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one hq hq1).mul_left (r * p * e)
  refine (hasSum_nat_add_iff' 1).1 ?_
  convert hg using 1
  · funext n
    simp only [linearFractionalMass, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
      mul_pow, pow_succ]
    ring
  · simp only [Finset.range_one, Finset.sum_singleton, linearFractionalMass,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [div_eq_mul_inv]
    ring

/-- `∑_k P(ξ = k) C(k, j + 1) e ^ (k - j - 1) = r p (1 - p) ^ j / (1 - (1 - p) e) ^ (j + 2)`: the
probability that exactly `j + 1` of the root's children survive, before the factor `s ^ (j + 1)`.
-/
private lemma hasSum_linearFractionalMass_choose (hp : 0 < p) (hp1 : p ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (he1 : e ≤ 1) (j : ℕ) :
    HasSum (fun k => linearFractionalMass p r k * (k.choose (j + 1) : ℝ) * e ^ (k - (j + 1)))
      (r * p * (1 - p) ^ j / (1 - (1 - p) * e) ^ (j + 2)) := by
  have hq : 0 ≤ (1 - p) * e := mul_nonneg (by linarith) he
  have hq1 : (1 - p) * e < 1 := by nlinarith
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (j + 1)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hq]; exact hq1)).mul_left (r * p * (1 - p) ^ j)
  refine (hasSum_nat_add_iff' (j + 1)).1 ?_
  have h0 : ∑ i ∈ Finset.range (j + 1),
      linearFractionalMass p r i * (i.choose (j + 1) : ℝ) * e ^ (i - (j + 1)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]; simp
  rw [h0, sub_zero]
  convert hg using 1
  · funext n
    rw [show n + (j + 1) = (n + j) + 1 by ring, linearFractionalMass,
      show n + j + 1 - (j + 1) = n by omega, show n + j + 1 = n + (j + 1) by ring, pow_add,
      mul_pow]
    ring
  · rw [div_eq_mul_one_div]

/-! #### Lists -/

private lemma ofReal_prod_map (f : ℕ → ℝ) (xs : List ℕ) (h : ∀ x ∈ xs, 0 ≤ f x) :
    ENNReal.ofReal (xs.map f).prod = (xs.map fun x => ENNReal.ofReal (f x)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ENNReal.ofReal_mul (h x (by simp)), ih fun z hz => h z (by simp [hz])]

private lemma prod_map_eq_prod_range {M : Type*} [CommMonoid M] (g : ℕ → M) (xs : List ℕ) :
    (xs.map g).prod = ∏ i ∈ Finset.range xs.length, g (xs.getD i 0) := by
  conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
  rw [List.map_ofFn, List.prod_ofFn,
    ← Fin.prod_univ_eq_prod_range (fun i => g (xs.getD i 0)) xs.length]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- **The coalescent point process of i.i.d. branch lengths, stopped at depth `T`.** Let
`H₁, H₂, …` be independent with `P(H_i > n) = F n`. The tree with node depths
`[T, H₁, …, H_{N_T - 1}]`, where `N_T = min {i ≥ 1 | H_i > T}`, is `[T, x₁, …, x_{n-1}]`
(with every `x_i ∈ [1, T]`) exactly when `H_i = x_i` for `i < n` and `H_n > T`; this event has
probability `cppTreeProb F T [T, x₁, …, x_{n-1}] = P(H > T) ∏ P(H = x_i)`. -/
theorem measure_cppTree_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → ℕ∞} (hind : ProbabilityTheory.iIndepFun H P)
    (hmeas : ∀ i, Measurable (H i)) {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n)
    (htail : ∀ i (n : ℕ), P {ω | (n : ℕ∞) < H i ω} = ENNReal.ofReal (F n)) {T : ℕ}
    {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T) :
    P {ω | (∀ i (hi : i < xs.length), H (i + 1) ω = xs[i]) ∧ (T : ℕ∞) < H (xs.length + 1) ω} =
      ENNReal.ofReal (cppTreeProb F T (T :: xs)) := by
  -- `P(H_i = x) = F (x - 1) - F x` for `x ≥ 1`
  have hpt : ∀ i (x : ℕ), 1 ≤ x →
      P (H i ⁻¹' {(x : ℕ∞)}) = ENNReal.ofReal (F (x - 1) - F x) := by
    intro i x hx
    have hset : H i ⁻¹' {(x : ℕ∞)} =
        {ω | ((x - 1 : ℕ) : ℕ∞) < H i ω} \ {ω | (x : ℕ∞) < H i ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      constructor
      · rintro h
        rw [h]
        exact ⟨by exact_mod_cast (by omega : x - 1 < x), le_rfl⟩
      · rintro ⟨h1, h2⟩
        refine le_antisymm h2 ?_
        have : ((x - 1 : ℕ) : ℕ∞) + 1 ≤ H i ω := Order.add_one_le_of_lt h1
        rwa [show ((x - 1 : ℕ) : ℕ∞) + 1 = x by norm_cast; omega] at this
    have hsub : {ω | (x : ℕ∞) < H i ω} ⊆ {ω | ((x - 1 : ℕ) : ℕ∞) < H i ω} := fun ω h =>
      lt_of_le_of_lt (by exact_mod_cast Nat.sub_le x 1 : ((x - 1 : ℕ) : ℕ∞) ≤ x) h
    have hms : MeasurableSet {ω | (x : ℕ∞) < H i ω} :=
      (hmeas i) (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (x : ℕ∞)))
    rw [hset, measure_sdiff hsub hms.nullMeasurableSet (measure_ne_top _ _),
      htail, htail, ENNReal.ofReal_sub _ (hF x)]
  -- the event is an intersection of independent events
  set n := xs.length
  let sets : ℕ → Set ℕ∞ := fun j =>
    if j ≤ n then {((xs.getD (j - 1) 0 : ℕ) : ℕ∞)} else Set.Ioi (T : ℕ∞)
  let S := (Finset.range (n + 1)).map ⟨Nat.succ, Nat.succ_injective⟩
  have hev : {ω | (∀ i (hi : i < n), H (i + 1) ω = xs[i]) ∧ (T : ℕ∞) < H (n + 1) ω} =
      ⋂ j ∈ S, H j ⁻¹' sets j := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, S, Finset.mem_map,
      Finset.mem_range, Function.Embedding.coeFn_mk, forall_exists_index, and_imp, sets]
    constructor
    · rintro ⟨h1, h2⟩ j i hi rfl
      by_cases hin : i < n
      · rw [ite_eq_left (by omega), Set.mem_singleton_iff, Nat.succ_sub_one,
          List.getD_eq_getElem _ _ hin]
        exact h1 i hin
      · have : i = n := by omega
        subst this
        rw [ite_eq_right (by omega)]
        exact h2
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h (i + 1) i (by omega) rfl
        rwa [ite_eq_left (by omega), Set.mem_singleton_iff, Nat.add_sub_cancel,
          List.getD_eq_getElem _ _ hi] at this
      · have := h (n + 1) n (by omega) rfl
        rwa [ite_eq_right (by omega)] at this
  rw [hev, hind.measure_inter_preimage_eq_mul S (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_map, Finset.prod_range_succ]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, sets,
    ite_eq_right (by omega : ¬n + 1 ≤ n)]
  have hprod : ∏ i ∈ Finset.range n, P (H (i + 1) ⁻¹' if i + 1 ≤ n then
      {((xs.getD (i + 1 - 1) 0 : ℕ) : ℕ∞)} else Set.Ioi (T : ℕ∞)) =
      (xs.map fun x => ENNReal.ofReal (F (x - 1) - F x)).prod := by
    rw [prod_map_eq_prod_range]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ite_eq_left (by omega), Nat.add_sub_cancel, hpt _ _ (hxs _ ?_).1]
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hanti : ∀ x : ℕ, 1 ≤ x → 0 ≤ F (x - 1) - F x := by
    intro x hx
    have hsub : {ω | (x : ℕ∞) < H 0 ω} ⊆ {ω | ((x - 1 : ℕ) : ℕ∞) < H 0 ω} := fun ω h =>
      lt_of_le_of_lt (by exact_mod_cast Nat.sub_le x 1 : ((x - 1 : ℕ) : ℕ∞) ≤ x) h
    have h := measure_mono (μ := P) hsub
    rw [htail, htail, ENNReal.ofReal_le_ofReal_iff (hF _)] at h
    linarith
  rw [hprod, cppTreeProb, ite_eq_left ⟨rfl, hxs⟩, mul_comm, ENNReal.ofReal_mul (hF T),
    ofReal_prod_map _ _ fun x hx => hanti x (hxs x hx).1, ← htail (n + 1) T]
  rfl

private lemma prod_map_eq_pow_mul (f : ℕ → ℝ) (T : ℕ) (ys : List ℕ) (h : ∀ x ∈ ys, x ≤ T + 1) :
    (ys.map f).prod = f (T + 1) ^ ys.count (T + 1) * ((ys.filter (· ≤ T)).map f).prod := by
  induction ys with
  | nil => simp
  | cons x ys ih =>
    have hx := h x (by simp)
    rw [List.map_cons, List.prod_cons, ih fun z hz => h z (by simp [hz]), List.count_cons,
      List.filter_cons]
    by_cases hxT : x = T + 1
    · subst hxT
      simp [pow_succ]
      ring
    · have : x ≤ T := by omega
      simp [this, hxT]
      ring

/-- Cutting a concatenation `xs ++ b` after its entries `≤ T`, when `b` starts with `T + 1`. -/
private lemma takeWhile_dropWhile_append {T : ℕ} {xs b : List ℕ} (hxs : ∀ x ∈ xs, x ≤ T)
    (hb : b = [] ∨ ∃ zs, b = (T + 1) :: zs) :
    (xs ++ b).takeWhile (· ≤ T) = xs ∧ (xs ++ b).dropWhile (· ≤ T) = b := by
  induction xs with
  | nil =>
    rcases hb with rfl | ⟨zs, rfl⟩
    · simp
    · simp
  | cons x xs ih =>
    have hx := hxs x (by simp)
    obtain ⟨h1, h2⟩ := ih fun z hz => hxs z (by simp [hz])
    simp [hx, h1, h2]

/-! #### Concatenating genealogies -/

private lemma concatPow_succ_nil (g : PMF (List ℕ)) (d k : ℕ) :
    concatPow g d (k + 1) [] = g [] * concatPow g d k [] := by
  rw [concatPow_succ, PMF.bind_apply, tsum_eq_single []]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single []]
    · simp
    · intro b hb; simp [hb]
  · intro a ha
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun b => ?_)
    split_ifs with h
    · exact absurd (List.append_eq_nil_iff.1 h.symm).1 (by
        cases a with
        | nil => exact absurd rfl ha
        | cons x xs => simp)
    · rfl

/-- **First-block decomposition.** In a concatenation of genealogies of depth `T`, the first
nonempty one is read off a list `(T + 1) :: ys` as its entries up to the next `T + 1`. -/
private lemma concatPow_succ_cons {g : PMF (List ℕ)} {T : ℕ}
    (hg : ∀ τ ∈ g.support, τ = [] ∨ ∃ xs, τ = T :: xs ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T) (k : ℕ)
    (ys : List ℕ) :
    concatPow g (T + 1) (k + 1) ((T + 1) :: ys) =
      g [] * concatPow g (T + 1) k ((T + 1) :: ys) +
        g (T :: ys.takeWhile (· ≤ T)) * concatPow g (T + 1) k (ys.dropWhile (· ≤ T)) := by
  have hC := concatPow_support hg k
  rw [concatPow_succ, PMF.bind_apply, tsum_eq_add_tsum_ite []]
  congr 1
  · congr 1
    rw [PMF.map_apply, tsum_eq_single ((T + 1) :: ys)]
    · simp
    · intro b hb; simp [Ne.symm hb]
  · rw [tsum_eq_single (T :: ys.takeWhile (· ≤ T))]
    · rw [ite_eq_right (List.cons_ne_nil _ _), PMF.map_apply,
        tsum_eq_single (ys.dropWhile (· ≤ T))]
      · simp
      · intro b hb
        rw [ite_eq_right]
        intro h
        simp only [List.modifyHead_cons, List.cons_append, List.cons.injEq, true_and] at h
        exact absurd (List.append_cancel_left (h.symm.trans
          List.takeWhile_append_dropWhile.symm)) hb
    · intro a ha
      split_ifs with ha0
      · rfl
      by_cases hga : g a = 0
      · rw [hga, zero_mul]
      rcases hg a ((PMF.mem_support_iff g a).2 hga) with rfl | ⟨xs, rfl, hxs⟩
      · exact absurd rfl ha0
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun b => ?_)
      split_ifs with h
      swap
      · rfl
      simp only [List.modifyHead_cons, List.cons_append, List.cons.injEq, true_and] at h
      by_contra hb
      have hb' := hC b ((PMF.mem_support_iff _ b).2 hb)
      have hb'' : b = [] ∨ ∃ zs, b = (T + 1) :: zs := by
        rcases hb' with h | ⟨zs, h, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨zs, h⟩
      have := (takeWhile_dropWhile_append (fun x hx => (hxs x hx).2) hb'').1
      rw [← h] at this
      exact ha (by rw [this])

private lemma dropWhile_le (T : ℕ) (ys : List ℕ) (h : ∀ x ∈ ys, x ≤ T + 1) :
    ys.dropWhile (· ≤ T) = [] ∨ ∃ zs, ys.dropWhile (· ≤ T) = (T + 1) :: zs := by
  induction ys with
  | nil => simp
  | cons x ys ih =>
    by_cases hx : x ≤ T
    · simpa [List.dropWhile_cons, hx] using ih fun z hz => h z (by simp [hz])
    · have : x = T + 1 := by have := h x (by simp); omega
      subst this
      simp

/-- **Concatenating genealogies.** If a law `g` of genealogies of depth `T` gives
`T :: xs` the mass `σ ∏ w(x)`, the concatenation of `k` independent ones, with first entries
`T + 1`, gives a list `τ` with `j` entries `T + 1` the mass
`C(k, j) g([]) ^ (k - j) σ ^ j ∏ w(x)`, the product over the entries `x ≤ T`: choose which `j` of
the `k` genealogies are nonempty, and read them off `τ` between its entries `T + 1`. -/
private lemma concatPow_apply {g : PMF (List ℕ)} {T : ℕ} {σ : ℝ≥0∞} {w : ℕ → ℝ≥0∞}
    (hg : ∀ τ ∈ g.support, τ = [] ∨ ∃ xs, τ = T :: xs ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T)
    (hgw : ∀ xs, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ T) → g (T :: xs) = σ * (xs.map w).prod) (k : ℕ) :
    ∀ τ, (τ = [] ∨ ∃ ys, τ = (T + 1) :: ys ∧ ∀ x ∈ ys, 1 ≤ x ∧ x ≤ T + 1) →
      concatPow g (T + 1) k τ = (k.choose (τ.count (T + 1)) : ℝ≥0∞) *
        g [] ^ (k - τ.count (T + 1)) * σ ^ τ.count (T + 1) *
          ((τ.filter (· ≤ T)).map w).prod := by
  induction k with
  | zero =>
    intro τ hτ
    rcases hτ with rfl | ⟨ys, rfl, -⟩
    · simp [concatPow_zero]
    · simp [concatPow_zero, PMF.pure_apply]
  | succ k ih =>
    intro τ hτ
    rcases hτ with rfl | ⟨ys, rfl, hys⟩
    · rw [concatPow_succ_nil, ih [] (Or.inl rfl)]
      simp [pow_succ]
      ring
    · rw [concatPow_succ_cons hg]
      have hsplit : ys = ys.takeWhile (· ≤ T) ++ ys.dropWhile (· ≤ T) :=
        List.takeWhile_append_dropWhile.symm
      have htw : ∀ x ∈ ys.takeWhile (· ≤ T), 1 ≤ x ∧ x ≤ T := fun x hx =>
        ⟨(hys x ((List.takeWhile_sublist _).subset hx)).1, by
          simpa using List.mem_takeWhile_imp hx⟩
      have hdw : ys.dropWhile (· ≤ T) = [] ∨ ∃ zs, ys.dropWhile (· ≤ T) = (T + 1) :: zs ∧
          ∀ x ∈ zs, 1 ≤ x ∧ x ≤ T + 1 := by
        rcases dropWhile_le T ys (fun x hx => (hys x hx).2) with h | ⟨zs, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨zs, h, fun x hx => hys x ?_⟩
          rw [hsplit, h]
          simp [hx]
      rw [ih _ (Or.inr ⟨ys, rfl, hys⟩), ih _ hdw, hgw _ htw]
      have hc : ((T + 1) :: ys).count (T + 1) = (ys.dropWhile (· ≤ T)).count (T + 1) + 1 := by
        conv_lhs => rw [hsplit]
        rw [List.count_cons_self, List.count_append, List.count_eq_zero.2 fun h => by
          have := htw _ h; omega]
        ring
      have hf : ((T + 1) :: ys).filter (· ≤ T) =
          ys.takeWhile (· ≤ T) ++ (ys.dropWhile (· ≤ T)).filter (· ≤ T) := by
        conv_lhs => rw [hsplit]
        rw [List.filter_cons, ite_eq_right (by simp), List.filter_append,
          List.filter_eq_self.2 fun x hx => by simpa using (htw x hx).2]
      rw [hc, hf, List.map_append, List.prod_append]
      generalize (ys.dropWhile (· ≤ T)).count (T + 1) = j
      rcases le_or_gt (j + 1) k with hjk | hjk
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
        rw [show j + 1 + i - (j + 1) = i by omega, show j + 1 + i - j = i + 1 by omega,
          show j + 1 + i + 1 - (j + 1) = i + 1 by omega, Nat.choose_succ_succ]
        push_cast
        ring
      · rw [Nat.choose_eq_zero_of_lt hjk, show k + 1 - (j + 1) = k - j by omega,
          Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt hjk]
        push_cast
        ring

/-- The mixture over the offspring number, as a real series. -/
private lemma tsum_linearFractional_mul (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {e : ℝ} (he : 0 ≤ e) (J : ℕ) {A : ℝ}
    (hA : HasSum (fun k => linearFractionalMass p r k * (k.choose J : ℝ) * e ^ (k - J)) A) :
    ∑' k, linearFractional p r k * ((k.choose J : ℝ≥0∞) * ENNReal.ofReal e ^ (k - J)) =
      ENNReal.ofReal A := by
  have hnn : ∀ k, 0 ≤ linearFractionalMass p r k * (k.choose J : ℝ) * e ^ (k - J) := fun k =>
    mul_nonneg (mul_nonneg (linearFractionalMass_nonneg hp.le hp1 hr hr1 k) (Nat.cast_nonneg _))
      (pow_nonneg he _)
  rw [← hA.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hA.summable]
  refine tsum_congr fun k => ?_
  rw [linearFractional_apply hp hp1 hr hr1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow he,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (linearFractionalMass_nonneg hp.le hp1 hr hr1 k), mul_assoc]

/-! ### The law of the genealogy -/

/-- **The genealogy of one ancestor's family in a linear-fractional Galton–Watson tree** (the
finite-tree part of Lambert–Popovic 2013, Proposition 5.1, and of Cardona-Tobón–Palau 2026,
Proposition 2.1 and Lemma 2.3, whose i.i.d. claims for the whole population this does not state).
Let the offspring law be `(p, r)`-linear fractional with `0 < p < 1`, `0 ≤ r ≤ 1`, `p ≠ r`, and
keep each tip of generation `T` independently with probability `y ∈ [0, 1]` (`keep true = y`;
`y = 1` keeps them all). Write `F n = cppTail p r y n` for the expression
`(r - p) / (y (1 - p) m ^ n - (y (1 - p) - (r - p)))`, `m = r / p`, which for these parameters is
the tail of a law on `{1, 2, …, ∞}` (a fact that this theorem does not state), and
`s_T = y m ^ T F T`. Then no tip is kept with probability `1 - s_T`, and the genealogy of the kept
tips is `τ = [T, x₁, …, x_{n-1}]` with probability `s_T` times the probability
`F T ∏ (F (x_i - 1) - F x_i)` that the coalescent point process with i.i.d. branch lengths of tail
`F`, stopped at depth `T`, has these node depths (`cppTreeProb`, `measure_cppTree_eq`). So, when
`s_T > 0`, as for `0 < r` and `0 < y` (`toReal_genealogy_linearFractional_div`,
`toReal_genealogy_linearFractional_div_eq_measure`), the genealogy of the kept tips given that a
tip is kept has the law of the first stopped block of that coalescent point process. For
`y = 0`, and for `r = 0` at `T ≥ 1`, `s_T = 0`: almost surely no tip is kept, and there is no
conditional law. -/
theorem genealogy_linearFractional (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hpr : p ≠ r) {keep : PMF Bool} (hy : 0 ≤ y) (hkeep : keep true = ENNReal.ofReal y)
    (T : ℕ) (τ : List ℕ) :
    genealogy (linearFractional p r) keep T τ = ENNReal.ofReal
      (if τ = [] then 1 - y * (r / p) ^ T * cppTail p r y T
        else y * (r / p) ^ T * cppTail p r y T * cppTreeProb (cppTail p r y) T τ) := by
  have hy1 : y ≤ 1 := by
    have := PMF.coe_le_one keep true
    rwa [hkeep, ENNReal.ofReal_le_one] at this
  induction T generalizing τ with
  | zero =>
    have hF0 := cppTail_zero (p := p) (r := r) (y := y) hpr
    have hfalse : keep false = 1 - ENNReal.ofReal y := by
      have h := PMF.tsum_coe keep
      rw [tsum_bool, hkeep] at h
      rw [← h, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    rw [genealogy_zero, PMF.map_apply, tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one, hF0, hkeep, hfalse]
    rcases τ with _ | ⟨h, xs⟩
    · simp [ENNReal.ofReal_sub _ hy]
    · rcases xs with _ | ⟨x, xs⟩
      · by_cases h0 : h = 0
        · subst h0; simp [cppTreeProb, hF0]
        · simp [cppTreeProb, h0]
      · have : ¬ (h = 0 ∧ ∀ z ∈ x :: xs, 1 ≤ z ∧ z ≤ 0) := fun h' => by
          have := h'.2 x (by simp); omega
        rw [cppTreeProb, ite_eq_right this]
        simp
  | succ T ih =>
    have hF := cppTail_pos hp hp1 hr hpr hy
    have hs0 := survival_nonneg hp hp1 hr hpr hy T
    have hs1 := survival_le_one hp hp1 hr hpr hy hr1 hy1 T
    have hf : ∀ x, 1 ≤ x → 0 ≤ cppTail p r y (x - 1) - cppTail p r y x := fun x hx => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hx
      rw [show 1 + n - 1 = n by omega, add_comm]
      linarith [cppTail_succ_le hp hp1 hr hpr hy n]
    set F := cppTail p r y with hFdef
    set sT := y * (r / p) ^ T * F T with hsT
    have hg := genealogy_support (ν := linearFractional p r) (keep := keep) T
    have he : genealogy (linearFractional p r) keep T [] = ENNReal.ofReal (1 - sT) := by
      rw [ih]; simp
    have hgw : ∀ xs, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ T) →
        genealogy (linearFractional p r) keep T (T :: xs) =
          ENNReal.ofReal (sT * F T) * (xs.map fun x => ENNReal.ofReal (F (x - 1) - F x)).prod := by
      intro xs hxs
      rw [ih, ite_eq_right (List.cons_ne_nil _ _), cppTreeProb, ite_eq_left ⟨rfl, hxs⟩, ← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg hs0 (hF T).le),
        ofReal_prod_map _ _ fun x hx => hf x (hxs x hx).1]
    rw [genealogy_succ, PMF.bind_apply]
    by_cases hv : τ = [] ∨ ∃ ys, τ = (T + 1) :: ys ∧ ∀ x ∈ ys, 1 ≤ x ∧ x ≤ T + 1
    · simp_rw [concatPow_apply hg hgw _ τ hv, he]
      set J := τ.count (T + 1)
      set W := ((τ.filter (· ≤ T)).map fun x => ENNReal.ofReal (F (x - 1) - F x)).prod
      have hterm : ∀ k : ℕ, linearFractional p r k * ((k.choose J : ℝ≥0∞) *
          ENNReal.ofReal (1 - sT) ^ (k - J) * ENNReal.ofReal (sT * F T) ^ J * W) =
          linearFractional p r k * ((k.choose J : ℝ≥0∞) * ENNReal.ofReal (1 - sT) ^ (k - J)) *
            (ENNReal.ofReal (sT * F T) ^ J * W) := fun k => by ring
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right]
      have he0 : 0 ≤ 1 - sT := by linarith
      have he1 : 1 - sT ≤ 1 := by linarith
      rcases hv with rfl | ⟨ys, rfl, hys⟩
      · have hJ0 : J = 0 := by simp [J]
        have hW1 : W = 1 := by simp [W]
        rw [hJ0, hW1, tsum_linearFractional_mul hp hp1.le hr hr1 he0 0
          (hasSum_linearFractionalMass_pow hp hp1.le he0 he1), pow_zero, mul_one, mul_one,
          ite_eq_left rfl, identity_extinct hp hp1 hr hpr hy]
      · have hJ : J = ys.count (T + 1) + 1 := by simp [J]
        have hW : W = ENNReal.ofReal ((ys.filter (· ≤ T)).map fun x => F (x - 1) - F x).prod := by
          rw [ofReal_prod_map]
          · simp [W]
          · intro x hx
            exact hf x (hys x (List.mem_of_mem_filter hx)).1
        rw [hW, hJ]
        set j := ys.count (T + 1)
        have hDpos : 0 < 1 - (1 - p) * (1 - sT) := by nlinarith
        have hA : 0 ≤ r * p * (1 - p) ^ j / (1 - (1 - p) * (1 - sT)) ^ (j + 2) := by
          have : 0 ≤ 1 - p := by linarith
          positivity
        rw [tsum_linearFractional_mul hp hp1.le hr hr1 he0 (j + 1)
          (hasSum_linearFractionalMass_choose hp hp1.le he0 he1 j),
          ← ENNReal.ofReal_pow (mul_nonneg hs0 (hF T).le),
          ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hs0 (hF T).le) _), ← ENNReal.ofReal_mul hA,
          ite_eq_right (List.cons_ne_nil _ _), cppTreeProb, ite_eq_left ⟨rfl, hys⟩,
          prod_map_eq_pow_mul _ T ys fun x hx => (hys x hx).2, Nat.add_sub_cancel]
        congr 1
        rw [← mul_assoc, identity_block hp hp1 hr hpr hy T j]
        ring
    · have h0 : ∀ k, concatPow (genealogy (linearFractional p r) keep T) (T + 1) k τ = 0 :=
        fun k => (PMF.apply_eq_zero_iff _ _).2 fun hmem => hv (concatPow_support hg k τ hmem)
      simp only [h0, mul_zero, tsum_zero]
      have hne : τ ≠ [] := fun h => hv (Or.inl h)
      rw [ite_eq_right hne]
      rcases τ with _ | ⟨h, ys⟩
      · exact absurd rfl hne
      · rw [cppTreeProb, ite_eq_right, mul_zero, ENNReal.ofReal_zero]
        rintro ⟨rfl, hys⟩
        exact hv (Or.inr ⟨ys, rfl, hys⟩)

/-! ### Consequences: the number of kept tips and the conditional laws -/

private lemma tsum_length_eq_pow (w : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' xs : List ℕ, (if xs.length = n then (xs.map w).prod else 0) = (∑' x, w x) ^ n := by
  induction n with
  | zero =>
    rw [tsum_eq_single []]
    · simp
    · intro xs hxs
      rw [ite_eq_right (by simpa using hxs)]
  | succ n ih =>
    have hinj : Function.Injective fun q : ℕ × List ℕ => q.1 :: q.2 := fun a b h => by
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    rw [← hinj.tsum_eq, tsum_prod (f := fun (x : ℕ) (xs : List ℕ) =>
      if (x :: xs).length = n + 1 then ((x :: xs).map w).prod else 0)]
    · simp only [List.length_cons, add_left_inj, List.map_cons, List.prod_cons]
      have : ∀ x : ℕ, ∑' xs : List ℕ, (if xs.length = n then w x * (xs.map w).prod else 0) =
          w x * (∑' x, w x) ^ n := fun x => by
        rw [← ih, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun xs => ?_
        split_ifs <;> simp
      simp_rw [this]
      rw [ENNReal.tsum_mul_right, pow_succ']
    · intro τ hτ
      rcases τ with _ | ⟨x, xs⟩
      · simp at hτ
      · exact ⟨(x, xs), rfl⟩

private lemma map_length_apply (G : PMF (List ℕ)) (n : ℕ) :
    G.map List.length n = ∑' τ : List ℕ, if τ.length = n then G τ else 0 := by
  rw [PMF.map_apply]
  refine tsum_congr fun τ => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private lemma ite_forall_prod (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ≥0∞) (xs : List ℕ) :
    (if ∀ x ∈ xs, P x then (xs.map f).prod else 0) =
      (xs.map fun x => if P x then f x else 0).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.prod_cons]
    by_cases hx : P x
    · simp only [hx, true_and, ↓reduceIte, ← ih]
      split_ifs <;> simp
    · simp [hx]

private lemma sum_Icc_sub (F : ℕ → ℝ) (T : ℕ) :
    ∑ x ∈ Finset.Icc 1 T, (F (x - 1) - F x) = F 0 - F T := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [show ∀ k, 1 + k - 1 = k by intro k; omega, add_comm 1]
  exact Finset.sum_range_sub' F T

private lemma cppTail_le_one (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hpr : p ≠ r) (hy : 0 ≤ y)
    (n : ℕ) : cppTail p r y n ≤ 1 := by
  induction n with
  | zero => rw [cppTail_zero hpr]
  | succ n ih => exact (cppTail_succ_le hp hp1 hr hpr hy n).trans ih

/-- **The law of the number of kept tips.** Under the hypotheses of
`genealogy_linearFractional`, the number `K` of kept tips of generation `T` (the length of the
genealogy) is `0` with probability `1 - s_T` and `n ≥ 1` with probability
`s_T F T (1 - F T) ^ (n - 1)`. So, when `s_T > 0`, as for `0 < r` and `0 < y`
(`toReal_map_length_genealogy_linearFractional_div`), given `K ≥ 1` it is geometric on
`{1, 2, …}` with failure probability `1 - F T`, which is the law of `N_T = min {i ≥ 1 | H_i > T}`
for i.i.d. branch lengths `H_i` with tail `F` (a fact that this theorem does not state). For
`y = 0`, and for `r = 0` at `T ≥ 1`, `K = 0` almost surely. -/
theorem map_length_genealogy_linearFractional (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hpr : p ≠ r) {keep : PMF Bool} (hy : 0 ≤ y)
    (hkeep : keep true = ENNReal.ofReal y) (T n : ℕ) :
    (genealogy (linearFractional p r) keep T).map List.length n = ENNReal.ofReal
      (if n = 0 then 1 - y * (r / p) ^ T * cppTail p r y T
        else y * (r / p) ^ T * cppTail p r y T * cppTail p r y T *
          (1 - cppTail p r y T) ^ (n - 1)) := by
  have hG := genealogy_linearFractional hp hp1 hr hr1 hpr hy hkeep T
  set F := cppTail p r y with hFdef
  have hF := cppTail_pos hp hp1 hr hpr hy
  have hs0 := survival_nonneg hp hp1 hr hpr hy T
  have hf : ∀ x, 1 ≤ x → 0 ≤ F (x - 1) - F x := fun x hx => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show 1 + n - 1 = n by omega, add_comm]
    linarith [cppTail_succ_le hp hp1 hr hpr hy n]
  rw [map_length_apply]
  rcases n with _ | k
  · rw [tsum_eq_single [], hG, ite_eq_left (by simp), ite_eq_left rfl, ite_eq_left rfl]
    intro τ hτ
    rw [ite_eq_right (by simpa using fun h => hτ (List.length_eq_zero_iff.1 h))]
  · have hinj : Function.Injective fun q : ℕ × List ℕ => q.1 :: q.2 := fun a b h => by
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    rw [← hinj.tsum_eq, tsum_prod (f := fun (x : ℕ) (xs : List ℕ) =>
      if (x :: xs).length = k + 1 then genealogy (linearFractional p r) keep T (x :: xs) else 0)]
    swap
    · intro τ hτ
      rcases τ with _ | ⟨x, xs⟩
      · simp at hτ
      · exact ⟨(x, xs), rfl⟩
    rw [tsum_eq_single T]
    swap
    · intro h hh
      refine tsum_eq_zero_iff.2 fun xs => ?_
      simp only [List.length_cons, add_left_inj]
      split_ifs
      · rw [hG, ite_eq_right (List.cons_ne_nil _ _), cppTreeProb, ite_eq_right (by tauto),
          mul_zero, ENNReal.ofReal_zero]
      · rfl
    simp only [List.length_cons, add_left_inj, hG, ite_eq_right (List.cons_ne_nil _ _),
      cppTreeProb, true_and, Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false,
      ↓reduceIte]
    have hw : ∀ xs : List ℕ, ENNReal.ofReal (y * (r / p) ^ T * F T *
        (if ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T then F T * (xs.map fun x => F (x - 1) - F x).prod else 0)) =
        ENNReal.ofReal (y * (r / p) ^ T * F T * F T) *
          (xs.map fun x => if 1 ≤ x ∧ x ≤ T then ENNReal.ofReal (F (x - 1) - F x) else 0).prod :=
      fun xs => by
        rw [← ite_forall_prod]
        split_ifs with h
        · rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hs0 (hF T).le),
            ofReal_prod_map _ _ fun x hx => hf x (h x hx).1]
        · simp
    simp_rw [hw]
    have : ∀ xs : List ℕ, (if xs.length = k then ENNReal.ofReal (y * (r / p) ^ T * F T * F T) *
        (xs.map fun x => if 1 ≤ x ∧ x ≤ T then ENNReal.ofReal (F (x - 1) - F x) else 0).prod
        else 0) = ENNReal.ofReal (y * (r / p) ^ T * F T * F T) *
        (if xs.length = k then
          (xs.map fun x => if 1 ≤ x ∧ x ≤ T then ENNReal.ofReal (F (x - 1) - F x) else 0).prod
          else 0) := fun xs => by split_ifs <;> simp
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, tsum_length_eq_pow,
      tsum_eq_sum (s := Finset.Icc 1 T) (fun x hx => by
        rw [ite_eq_right (by simpa using hx)]), ← Finset.sum_congr rfl fun x hx =>
        (ite_eq_left (Finset.mem_Icc.1 hx)).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun x hx => hf x (Finset.mem_Icc.1 hx).1, sum_Icc_sub]
    have hF0 : F 0 = 1 := cppTail_zero hpr
    have hle : F T ≤ 1 := cppTail_le_one hp hp1 hr hpr hy T
    have hsF : 0 ≤ y * (r / p) ^ T * F T * F T := mul_nonneg hs0 (hF T).le
    rw [hF0, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul hsF]

private lemma cppTail_antitone (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hpr : p ≠ r)
    (hy : 0 ≤ y) : Antitone (cppTail p r y) :=
  antitone_nat_of_succ_le fun n => cppTail_succ_le hp hp1 hr hpr hy n

private lemma cppTreeProb_nonneg (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hpr : p ≠ r)
    (hy : 0 ≤ y) (T : ℕ) (τ : List ℕ) : 0 ≤ cppTreeProb (cppTail p r y) T τ := by
  rcases τ with _ | ⟨h, xs⟩
  · exact le_rfl
  · rw [cppTreeProb]
    split_ifs with hx
    · refine mul_nonneg (cppTail_pos hp hp1 hr hpr hy T).le (List.prod_nonneg fun a ha => ?_)
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 ha
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (hx.2 x hx').1
      rw [hn, show 1 + n - 1 = n by omega, add_comm]
      linarith [cppTail_succ_le hp hp1 hr hpr hy n]
    · exact le_rfl

private lemma survival_pos (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hpr : p ≠ r) (hy : 0 < y)
    (T : ℕ) : 0 < y * (r / p) ^ T * cppTail p r y T := by
  have := cppTail_pos hp hp1 hr.le hpr hy.le T
  have : 0 < r / p := div_pos hr hp
  positivity

/-- **Likelihood of the reduced tree** (Cardona-Tobón–Palau 2026, Lemmas 2.2 and 2.4). Let
`0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, and keep each tip with probability `y > 0`. Then a tip of
generation `T` is kept with positive probability (a fact that the proof uses and this theorem does
not state), and given that one is, the genealogy `τ ≠ []` of the kept tips has probability
`cppTreeProb (cppTail p r y) T τ`: for `τ = [T, x₁, …, x_{n-1}]` with every `x_i ∈ [1, T]` it is
`P(H > T) ∏ P(H = x_i)`, the probability that the coalescent point process with i.i.d. branch
lengths `H` of tail `cppTail p r y` stopped at depth `T` has the node depths `τ`
(`measure_cppTree_eq`, `toReal_genealogy_linearFractional_div_eq_measure`), and it is `0` for
every other nonempty list. For `y = 1` this is the tree of all tips descending from the root, the
ancestor `T` generations back; for `y < 1` it is the tree of a Bernoulli sample, and the tail is
the expression of `P(H_y > n)` of Lemma 2.3. -/
theorem toReal_genealogy_linearFractional_div (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hpr : p ≠ r) {keep : PMF Bool} (hy : 0 < y)
    (hkeep : keep true = ENNReal.ofReal y) (T : ℕ) {τ : List ℕ} (hτ : τ ≠ []) :
    (genealogy (linearFractional p r) keep T τ).toReal /
        (1 - (genealogy (linearFractional p r) keep T []).toReal) =
      cppTreeProb (cppTail p r y) T τ := by
  have hG := genealogy_linearFractional hp hp1 hr.le hr1 hpr hy.le hkeep T
  have hs := survival_pos hp hp1 hr hpr hy T
  have hy1 : y ≤ 1 := by
    have := PMF.coe_le_one keep true
    rwa [hkeep, ENNReal.ofReal_le_one] at this
  have hs1 := survival_le_one hp hp1 hr.le hpr hy.le hr1 hy1 T
  rw [hG, hG, ite_eq_right hτ, ite_eq_left rfl,
    ENNReal.toReal_ofReal (mul_nonneg hs.le (cppTreeProb_nonneg hp hp1 hr.le hpr hy.le T τ)),
    ENNReal.toReal_ofReal (by linarith), sub_sub_cancel, mul_div_cancel_left₀ _ hs.ne']

/-- **One ancestor's family is the first stopped block of a coalescent point process** (the
finite-tree part of Lambert–Popovic 2013, Proposition 5.1, and of Cardona-Tobón–Palau 2026,
Proposition 2.1 and Lemma 2.3). Let `0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, keep each tip with
probability `y > 0`, and let `H₁, H₂, …` be independent with `P(H_i > n) = cppTail p r y n`. Given
that a tip of generation `T` is kept, the genealogy of the kept tips is `[T, x₁, …, x_{n-1}]`, for
every `x_i ∈ [1, T]`, with the probability that `H_i = x_i` for `i < n` and `H_n > T`, which is the
probability that the tree with node depths `[T, H₁, …, H_{N_T - 1}]`,
`N_T = min {i ≥ 1 | H_i > T}`, has these node depths. The theorem compares only these lists;
every other nonempty list has genealogy probability `0` (`genealogy_support`). It is about one
ancestor's family: that the sequence `(H_i)` of the infinitely old population, or its thinned
sequence, is i.i.d., as the cited results state, is not stated here. -/
theorem toReal_genealogy_linearFractional_div_eq_measure (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hpr : p ≠ r) {keep : PMF Bool} (hy : 0 < y)
    (hkeep : keep true = ENNReal.ofReal y) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → ℕ∞} (hind : ProbabilityTheory.iIndepFun H P)
    (hmeas : ∀ i, Measurable (H i))
    (htail : ∀ i (n : ℕ), P {ω | (n : ℕ∞) < H i ω} = ENNReal.ofReal (cppTail p r y n))
    (T : ℕ) {xs : List ℕ} (hxs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T) :
    (genealogy (linearFractional p r) keep T (T :: xs)).toReal /
        (1 - (genealogy (linearFractional p r) keep T []).toReal) =
      (P {ω | (∀ i (hi : i < xs.length), H (i + 1) ω = xs[i]) ∧
        (T : ℕ∞) < H (xs.length + 1) ω}).toReal := by
  rw [toReal_genealogy_linearFractional_div hp hp1 hr hr1 hpr hy hkeep T (List.cons_ne_nil _ _),
    measure_cppTree_eq hind hmeas (fun n => (cppTail_pos hp hp1 hr.le hpr hy.le n).le) htail hxs,
    ENNReal.toReal_ofReal (cppTreeProb_nonneg hp hp1 hr.le hpr hy.le T _)]

/-- **`N_T` is geometric.** Let `0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, and keep each tip with
probability `y > 0`. Given that a tip of generation `T` is kept, the number of kept tips is `n ≥ 1`
with probability `P(H > T) P(H ≤ T) ^ (n - 1)`, where `P(H > T)` stands for `cppTail p r y T` and
`P(H ≤ T)` for `1 - cppTail p r y T`: the masses of the geometric law on `{1, 2, …}` with failure
probability `P(H ≤ T)`. -/
theorem toReal_map_length_genealogy_linearFractional_div (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hpr : p ≠ r) {keep : PMF Bool} (hy : 0 < y)
    (hkeep : keep true = ENNReal.ofReal y) (T : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((genealogy (linearFractional p r) keep T).map List.length n).toReal /
        (1 - (genealogy (linearFractional p r) keep T []).toReal) =
      cppTail p r y T * (1 - cppTail p r y T) ^ (n - 1) := by
  have hG := genealogy_linearFractional hp hp1 hr.le hr1 hpr hy.le hkeep T
  have hK := map_length_genealogy_linearFractional hp hp1 hr.le hr1 hpr hy.le hkeep T n
  have hs := survival_pos hp hp1 hr hpr hy T
  have hy1 : y ≤ 1 := by
    have := PMF.coe_le_one keep true
    rwa [hkeep, ENNReal.ofReal_le_one] at this
  have hs1 := survival_le_one hp hp1 hr.le hpr hy.le hr1 hy1 T
  have hF := cppTail_pos hp hp1 hr.le hpr hy.le T
  have hF1 := cppTail_le_one hp hp1 hr.le hpr hy.le T
  rw [hK, hG, ite_eq_right (by omega), ite_eq_left rfl,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hs.le hF.le) (pow_nonneg (by linarith) _)),
    ENNReal.toReal_ofReal (by linarith), sub_sub_cancel, div_eq_iff hs.ne']
  ring

private lemma prod_map_div (f : ℕ → ℝ) (c : ℝ) (xs : List ℕ) :
    (xs.map fun x => f x / c).prod = (xs.map f).prod / c ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ]
    ring

/-- **The reduced tree given the number of tips** (Cardona-Tobón–Palau 2026, Lemmas 2.2 and 2.4).
Let `0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, keep each tip with probability `y > 0`, and let `H` have the
tail `cppTail p r y`. Given that exactly `n = xs.length + 1` tips of generation `T` are kept, the
genealogy of the kept tips is `[T, x₁, …, x_{n-1}]`, for every `x_i ∈ [1, T]`, with probability
`∏ᵢ (P(H = xᵢ) / P(H ≤ T))`, where `P(H = x)` and `P(H ≤ T)` stand for
`cppTail p r y (x - 1) - cppTail p r y x` and `1 - cppTail p r y T`. So the node depths are i.i.d.
with the law of `H` given `H ≤ T`, a reading that this theorem does not state: it needs these
factors to be the masses of a law on `[1, T]`. -/
theorem toReal_genealogy_linearFractional_div_length (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hpr : p ≠ r) {keep : PMF Bool} (hy : 0 < y)
    (hkeep : keep true = ENNReal.ofReal y) (T : ℕ) {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T) :
    (genealogy (linearFractional p r) keep T (T :: xs)).toReal /
        ((genealogy (linearFractional p r) keep T).map List.length (xs.length + 1)).toReal =
      (xs.map fun x => (cppTail p r y (x - 1) - cppTail p r y x) / (1 - cppTail p r y T)).prod := by
  have hG := genealogy_linearFractional hp hp1 hr.le hr1 hpr hy.le hkeep T
  have hK := map_length_genealogy_linearFractional hp hp1 hr.le hr1 hpr hy.le hkeep T
    (xs.length + 1)
  have hs := survival_pos hp hp1 hr hpr hy T
  have hF := cppTail_pos hp hp1 hr.le hpr hy.le T
  have hF1 := cppTail_le_one hp hp1 hr.le hpr hy.le T
  have hnn := cppTreeProb_nonneg hp hp1 hr.le hpr hy.le T (T :: xs)
  rw [hG, hK, ite_eq_right (List.cons_ne_nil _ _), ite_eq_right (by omega),
    ENNReal.toReal_ofReal (mul_nonneg hs.le hnn),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hs.le hF.le) (pow_nonneg (by linarith) _)),
    cppTreeProb, ite_eq_left ⟨rfl, hxs⟩, prod_map_div, Nat.add_sub_cancel]
  rcases xs with _ | ⟨x, xs⟩
  · simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, mul_one, div_one]
    exact div_self (mul_pos hs hF).ne'
  · -- `T ≥ 1`, so `P(H ≤ T) ≥ P(H = 1) > 0`
    have hT : 1 ≤ T := (hxs x (by simp)).1.trans (hxs x (by simp)).2
    have hlt : cppTail p r y T < 1 := by
      have h01 := cppTail_sub_succ hp hp1 hr.le hpr hy.le 0
      rw [cppTail_zero hpr] at h01
      have hpos : 0 < y * (1 - p) * (r / p) ^ 0 * (r - p) ^ 2 /
          (p * den p r y 0 * den p r y (0 + 1)) := by
        have hc : r - p ≠ 0 := sub_ne_zero.2 hpr.symm
        have hd : 0 < den p r y 0 * den p r y 1 := by
          have := mul_pos (den_mul_pos hp hp1 hr.le hpr hy.le 0)
            (den_mul_pos hp hp1 hr.le hpr hy.le 1)
          have e : (r - p) * den p r y 0 * ((r - p) * den p r y 1) =
              (r - p) ^ 2 * (den p r y 0 * den p r y 1) := by ring
          rw [e] at this
          exact pos_of_mul_pos_right this (sq_nonneg _)
        have : 0 < 1 - p := by linarith
        rw [mul_assoc p, zero_add]
        positivity
      have hmono : cppTail p r y T ≤ cppTail p r y 1 := cppTail_antitone hp hp1 hr.le hpr hy.le hT
      linarith
    have hne : 1 - cppTail p r y T ≠ 0 := by linarith
    field_simp

/-! ### The generation sizes and the one-time marginals of the birth–death embedding -/

/-- **Generation sizes of a linear-fractional Galton–Watson process.** Let `0 < p < 1`,
`0 ≤ r ≤ 1` and `p ≠ r`. Started from one individual, `Z_T` is `0` with probability
`1 - m ^ T F` and `k ≥ 1` with probability `m ^ T F ^ 2 (1 - F) ^ (k - 1)`, where `m = r / p` and
`F = cppTail p r 1 T = (r - p) / ((1 - p) m ^ T - (1 - r))`, which for `0 < r` is the tail
`P(H > T)` of the branch lengths of the coalescent point process (`cppTail`). These are the
masses of the linear-fractional law with `F` and `m ^ T F` in place of `p` and `r`. For `r = 0`
and `T ≥ 1`, `m ^ T = 0` and `Z_T = 0`. -/
theorem law_linearFractional (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hpr : p ≠ r) (T k : ℕ) :
    law (linearFractional p r).toMeasure T {k} = ENNReal.ofReal
      (if k = 0 then 1 - (r / p) ^ T * cppTail p r 1 T
        else (r / p) ^ T * cppTail p r 1 T * cppTail p r 1 T *
          (1 - cppTail p r 1 T) ^ (k - 1)) := by
  rw [← toMeasure_map_length_genealogy,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
    map_length_genealogy_linearFractional hp hp1 hr hr1 hpr zero_le_one (by simp)]
  simp only [one_mul]

/-- **One-time marginals of the birth–death embedding** (the consequence at a single time of the
embedding of Athreya–Ney 1972, ch. III, §6, and Cardona-Tobón–Palau 2026, Lemma 3.1). For
`0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, the generation size `Z_n` of the `(p, r)`-linear-fractional
Galton–Watson process started from one individual has, at every generation `n`, Kendall's law at
time `n` of the linear birth–death process started from one individual with birth rate
`λ = (1 - p) (log p - log r) / (p - r)` and death rate `μ = (1 - r) (log p - log r) / (p - r)`.
The embedding itself, that `(Z_n)` is the birth–death process observed at integer times (the same
transition laws from every population size, and so the same joint laws at several times), is not
stated here: `MathlibExt.Probability.LinearBirthDeath` gives the birth–death laws only from one
individual and at one time, without a path space (as `GaltonWatson.law` describes the
Galton–Watson process by its generation laws). -/
theorem law_linearFractional_real_eq_prob (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hpr : p ≠ r) (n k : ℕ) :
    (law (linearFractional p r).toMeasure n).real {k} =
      LinearBirthDeath.prob ((1 - p) * (Real.log p - Real.log r) / (p - r))
        ((1 - r) * (Real.log p - Real.log r) / (p - r)) n k := by
  have hc : p - r ≠ 0 := sub_ne_zero.2 hpr
  have hX : Real.log p - Real.log r ≠ 0 :=
    sub_ne_zero.2 fun h => hpr (Real.log_injOn_pos hp hr h)
  set L := (Real.log p - Real.log r) / (p - r) with hLdef
  have hL : L ≠ 0 := div_ne_zero hX hc
  rw [show (1 - p) * (Real.log p - Real.log r) / (p - r) = (1 - p) * L by rw [hLdef]; ring,
    show (1 - r) * (Real.log p - Real.log r) / (p - r) = (1 - r) * L by rw [hLdef]; ring]
  have hbd : (1 - p) * L ≠ (1 - r) * L := fun h => hpr (by linarith [mul_right_cancel₀ hL h])
  have hE : Real.exp (((1 - p) * L - (1 - r) * L) * n) = (r / p) ^ n := by
    have : (1 - p) * L - (1 - r) * L = Real.log (r / p) := by
      rw [Real.log_div hr.ne' hp.ne', hLdef]
      field_simp
      ring
    rw [this, mul_comm, Real.exp_nat_mul, Real.exp_log (div_pos hr hp)]
  have hF := cppTail_pos hp hp1 hr.le hpr zero_le_one n
  have hs1 := survival_le_one hp hp1 hr.le hpr zero_le_one hr1 le_rfl n
  have hF1 := cppTail_le_one hp hp1 hr.le hpr zero_le_one n
  have hd := den_ne_zero hp hp1 hr.le hpr zero_le_one n
  have hm : 0 < (r / p) ^ n := pow_pos (div_pos hr hp) n
  have hden : den p r 1 n = (1 - p) * (r / p) ^ n - (1 - r) := by rw [den]; ring
  rw [hden] at hd
  have hF' : cppTail p r 1 n = (r - p) / ((1 - p) * (r / p) ^ n - (1 - r)) := by
    rw [cppTail_eq, hden]
  have hα : LinearBirthDeath.extinctionProb ((1 - p) * L) ((1 - r) * L) n =
      1 - (r / p) ^ n * cppTail p r 1 n := by
    rw [LinearBirthDeath.extinctionProb, ite_eq_right hbd, hE, hF',
      show (1 - p) * L * (r / p) ^ n - (1 - r) * L = L * ((1 - p) * (r / p) ^ n - (1 - r)) by ring,
      show (1 - r) * L * ((r / p) ^ n - 1) = L * ((1 - r) * ((r / p) ^ n - 1)) by ring,
      mul_div_mul_left _ _ hL, eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div,
      div_eq_one_iff_eq hd]
    ring
  have hβ : LinearBirthDeath.geomRatio ((1 - p) * L) ((1 - r) * L) n = 1 - cppTail p r 1 n := by
    rw [LinearBirthDeath.geomRatio, ite_eq_right hbd, hE, hF',
      show (1 - p) * L * (r / p) ^ n - (1 - r) * L = L * ((1 - p) * (r / p) ^ n - (1 - r)) by ring,
      show (1 - p) * L * ((r / p) ^ n - 1) = L * ((1 - p) * ((r / p) ^ n - 1)) by ring,
      mul_div_mul_left _ _ hL, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hd]
    ring
  rw [measureReal_def, law_linearFractional hp hp1 hr.le hr1 hpr]
  rcases k with _ | k
  · rw [ite_eq_left rfl, ENNReal.toReal_ofReal (by simpa using hs1), LinearBirthDeath.prob, hα]
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg hm.le hF.le) hF.le)
        (pow_nonneg (by linarith) _)), LinearBirthDeath.prob, hα, hβ]
    ring

/-- An identity of rational expressions, for all real `p`, `r`, `y`: the expression
`cppTail p r y`, under its hypotheses the tail of the Bernoulli-sampled coalescent point process,
has the algebraic shape `(r' - p') / ((1 - p') m ^ n - (1 - r'))` of `cppTail p r 1` with `p, r`
replaced by `p' = 1 - y (1 - p)` and `r' = 1 - y (1 - p) + r - p` and with `m = r / p`, the mean of
the original law, kept (not replaced by `r' / p'`). The numbers `p'`, `r'` need not be parameters
of an offspring law: `r' = 5 / 4` for `p = y = 1 / 2` and `r = 1`. -/
theorem cppTail_eq_sampled (p r y : ℝ) (n : ℕ) :
    cppTail p r y n = ((1 - y * (1 - p) + r - p) - (1 - y * (1 - p))) /
      ((1 - (1 - y * (1 - p))) * (r / p) ^ n - (1 - (1 - y * (1 - p) + r - p))) := by
  rw [cppTail]
  ring_nf

end MathlibExt.Probability.GaltonWatson

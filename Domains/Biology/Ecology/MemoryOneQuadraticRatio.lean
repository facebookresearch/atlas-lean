/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Payoffs of memory-one strategies as ratios of quadratic forms

In the iterated prisoner's dilemma with stage payoffs `R, S, T, P` to the first player after
the outcomes `CC, CD, DC, DD` (own move first), a memory-one strategy is a vector
`p ∈ [0, 1]⁴` (`IsStrategy`) of cooperation probabilities after each outcome. Against a
memory-one opponent `q`, play is the Markov chain `M(p, q)` (`markovMatrix`) on the four
outcomes, in which the opponent sees `CD` and `DC` swapped, and the long-run payoff is
`u_q(p) = v · (R, S, T, P)` for a stationary distribution `v` of `M(p, q)` (`longRunPayoff`).

Glynatsi and Knight write `u_q(p)` as a ratio of quadratic forms in `p`,
`(½ p Q pᵀ + c · p + a) / (½ p Q̄ pᵀ + c̄ · p + ā)`, whose coefficients are explicit integer
polynomials in `q` and the payoffs (`numeratorQ`, `denominatorQ`, `numeratorC`,
`denominatorC`, `numeratorA`, `denominatorA`). The numerator and the denominator are minus the
Press–Dyson determinants `D(p, q, (R, S, T, P))` and `D(p, q, 1)` (`pdDet_payoffX`,
`pdDet_one`), so the ratio is Press and Dyson's formula for the stationary payoff
(`dotProduct_eq_div_pdDet`). For memory-one strategies the denominator is nonzero exactly
when `M(p, q)` has a unique stationary distribution, which fails for instance for
`p = (1, 1, 0, 0)` against every `q`.

The theorem `memoryOne_payoff_quadratic_ratio` states Theorems 1 and 2 of Glynatsi and Knight
together, with that uniqueness condition, and Theorem 2 for local maximizers over `[0, 1]⁴`.
The undocumented lemmas `payoffDenominator_ne_zero_iff` and `mem_candidateSet_of_isLocalMaxOn`
support it: the first proves the uniqueness clause, the second the clause on maximizers.

## References

* N. E. Glynatsi and V. A. Knight, "Using a theory of mind to find best responses to
  memory-one strategies", Scientific Reports 10 (2020), 17287, Eqs. (1)–(14), Theorems 1
  and 2. https://doi.org/10.1038/s41598-020-74181-y
* W. H. Press and F. J. Dyson, "Iterated Prisoner's Dilemma contains strategies that dominate
  any evolutionary opponent", Proc. Natl. Acad. Sci. USA 109 (2012), 10409–10413,
  Eqs. (1)–(7).
-/

@[expose] public section

namespace Domains.Biology.Ecology.MemoryOneQuadraticRatio

open Filter Matrix MvPolynomial Topology
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
open Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
open MathlibExt.Probability.FiniteMarkovChainConvergence

/-! ### The coefficients -/

section Coefficients

variable {K : Type*} [CommRing K]

-- The matrix `Q` of Glynatsi and Knight's Eq. (5), for stage payoffs `R, S, T, P` and the
-- opponent's vector `q`, over any commutative ring; `q 0, q 1, q 2, q 3` are their
-- `q₁, q₂, q₃, q₄`.
def numeratorQ (R S T P : K) (q : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  !![0, -(q 0 - q 2) * (P * q 1 - P - T * q 3), (q 0 - q 1) * (P * q 2 - S * q 3),
      (q 0 - q 3) * (S * q 1 - S - T * q 2);
    -(q 0 - q 2) * (P * q 1 - P - T * q 3), 0, (q 1 - q 2) * (P * q 0 - P - R * q 3),
      -(q 2 - q 3) * (R * q 1 - R - T * q 0 + T);
    (q 0 - q 1) * (P * q 2 - S * q 3), (q 1 - q 2) * (P * q 0 - P - R * q 3), 0,
      (q 1 - q 3) * (R * q 2 - S * q 0 + S);
    (q 0 - q 3) * (S * q 1 - S - T * q 2), -(q 2 - q 3) * (R * q 1 - R - T * q 0 + T),
      (q 1 - q 3) * (R * q 2 - S * q 0 + S), 0]

-- The matrix `Q̄` of Glynatsi and Knight's Eq. (6).
def denominatorQ (q : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  !![0, -(q 0 - q 2) * (q 1 - q 3 - 1), (q 0 - q 1) * (q 2 - q 3),
      (q 0 - q 3) * (q 1 - q 2 - 1);
    -(q 0 - q 2) * (q 1 - q 3 - 1), 0, (q 1 - q 2) * (q 0 - q 3 - 1),
      (q 0 - q 1) * (q 2 - q 3);
    (q 0 - q 1) * (q 2 - q 3), (q 1 - q 2) * (q 0 - q 3 - 1), 0,
      -(q 1 - q 3) * (q 0 - q 2 - 1);
    (q 0 - q 3) * (q 1 - q 2 - 1), (q 0 - q 1) * (q 2 - q 3),
      -(q 1 - q 3) * (q 0 - q 2 - 1), 0]

-- The vector `c` of Glynatsi and Knight's Eq. (7).
def numeratorC (R S T P : K) (q : Fin 4 → K) : Fin 4 → K :=
  ![q 0 * (P * q 1 - P - T * q 3),
    -(q 2 - 1) * (P * q 1 - P - T * q 3),
    -P * q 0 * q 1 + P * q 1 * q 2 + P * q 1 - P * q 2 + R * q 1 * q 3 - S * q 1 * q 3 +
      S * q 3,
    -R * q 1 * q 3 + R * q 3 + S * q 1 * q 3 - S * q 1 - S * q 3 + S + T * q 0 * q 3 -
      T * q 2 * q 3 + T * q 2 - T * q 3]

-- The vector `c̄` of Glynatsi and Knight's Eq. (8).
def denominatorC (q : Fin 4 → K) : Fin 4 → K :=
  ![q 0 * (q 1 - q 3 - 1),
    -(q 2 - 1) * (q 1 - q 3 - 1),
    -q 0 * q 1 + q 1 * q 2 + q 1 - q 2 + q 3,
    q 0 * q 3 - q 1 - q 2 * q 3 + q 2 - q 3 + 1]

-- The constant `a = -P q₂ + P + T q₄` of Glynatsi and Knight's Theorem 1.
def numeratorA (T P : K) (q : Fin 4 → K) : K :=
  -P * q 1 + P + T * q 3

-- The constant `ā = -q₂ + q₄ + 1` of Glynatsi and Knight's Theorem 1.
def denominatorA (q : Fin 4 → K) : K :=
  -q 1 + q 3 + 1

/- `Q` is symmetric. -/
theorem numeratorQ_isSymm (R S T P : K) (q : Fin 4 → K) : (numeratorQ R S T P q).IsSymm :=
  IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/- `Q` has zero diagonal. -/
theorem numeratorQ_apply_self (R S T P : K) (q : Fin 4 → K) (i : Fin 4) :
    numeratorQ R S T P q i i = 0 := by
  fin_cases i <;> rfl

/- `Q̄` is symmetric. -/
theorem denominatorQ_isSymm (q : Fin 4 → K) : (denominatorQ q).IsSymm :=
  IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/- `Q̄` has zero diagonal. -/
theorem denominatorQ_apply_self (q : Fin 4 → K) (i : Fin 4) : denominatorQ q i i = 0 := by
  fin_cases i <;> rfl

end Coefficients

/-! ### The quadratic forms -/

-- The quadratic form `½ p A pᵀ + b · p + c` of `p ∈ ℝ⁴`, with `p A pᵀ = p ⬝ᵥ A *ᵥ p`.
noncomputable def quadraticForm (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ) (c : ℝ)
    (p : Fin 4 → ℝ) : ℝ :=
  1 / 2 * (p ⬝ᵥ A *ᵥ p) + b ⬝ᵥ p + c

-- The numerator `½ p Q pᵀ + c · p + a` of Glynatsi and Knight's Eq. (4), with `Q, c, a` taken
-- at the stage payoffs `R, S, T, P` and the opponent's vector `q`.
noncomputable def payoffNumerator (R S T P : ℝ) (q p : Fin 4 → ℝ) : ℝ :=
  quadraticForm (numeratorQ R S T P q) (numeratorC R S T P q) (numeratorA T P q) p

-- The denominator `½ p Q̄ pᵀ + c̄ · p + ā` of Glynatsi and Knight's Eq. (4), with `Q̄, c̄, ā`
-- taken at the opponent's vector `q`.
noncomputable def payoffDenominator (q p : Fin 4 → ℝ) : ℝ :=
  quadraticForm (denominatorQ q) (denominatorC q) (denominatorA q) p

/- For all real vectors `p, q`, the denominator is minus the Press–Dyson determinant
`D(p, q, 1)`. -/
theorem pdDet_one (p q : Fin 4 → ℝ) : pdDet p q 1 = -payoffDenominator q p := by
  simp only [pdDet, payoffDenominator, quadraticForm, denominatorQ, denominatorC,
    denominatorA, pTilde, qTilde, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Matrix.submatrix, Fin.succAbove, dotProduct, mulVec, Fin.sum_univ_four, Fin.lt_def]
  ring

/- For all real vectors `p, q` and payoffs, the numerator is minus the Press–Dyson determinant
`D(p, q, (R, S, T, P))`. -/
theorem pdDet_payoffX (R S T P : ℝ) (p q : Fin 4 → ℝ) :
    pdDet p q (payoffX R S T P) = -payoffNumerator R S T P q p := by
  simp only [pdDet, payoffNumerator, quadraticForm, numeratorQ, numeratorC, numeratorA,
    pTilde, qTilde, payoffX, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Matrix.submatrix, Fin.succAbove, dotProduct, mulVec, Fin.sum_univ_four, Fin.lt_def]
  ring

/-! ### Stationary distributions and the long-run payoff -/

open scoped Classical in
-- A stationary distribution of `M(p, q)`, chosen with `Classical.choose` when `p` and `q` are
-- memory-one strategies (one exists, `exists_stationary`), and `0` otherwise.
noncomputable def stationaryVector (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if h : IsStrategy p ∧ IsStrategy q then
    Classical.choose (exists_stationary (markovMatrix_mem_rowStochastic_of_mem_Icc h.1 h.2))
  else 0

/-- **Long-run payoff of a memory-one strategy.** For stage payoffs `R, S, T, P` and vectors
`p, q`, the long-run payoff of `p` against `q` is `u_q(p) = v · (R, S, T, P)`. For
`p, q ∈ [0, 1]⁴`, `v` is the stationary distribution of the outcome chain `M(p, q)`
(`markovMatrix`), a vector with `v ≥ 0`, `∑ v = 1` and `v M(p, q) = v`, that `Classical.choose`
picks from `exists_stationary` (any one of them when there are several); otherwise `v = 0`.

Source: N. E. Glynatsi and V. A. Knight, Scientific Reports 10 (2020), 17287, Eqs. (2)–(3),
which take `v` to be the stationary distribution; the choice among several, and the value outside
`[0, 1]⁴`, are conventions of this definition. -/
noncomputable def longRunPayoff (R S T P : ℝ) (p q : Fin 4 → ℝ) : ℝ :=
  stationaryVector p q ⬝ᵥ payoffX R S T P

/- For memory-one strategies `p, q ∈ [0, 1]⁴`, the chosen vector is a stationary distribution
of `M(p, q)`. -/
theorem isStationary_stationaryVector {p q : Fin 4 → ℝ} (hp : IsStrategy p)
    (hq : IsStrategy q) : IsStationary (markovMatrix p q) (stationaryVector p q) := by
  rw [stationaryVector, dite_eq_left ⟨hp, hq⟩]
  obtain ⟨h0, h1, h2⟩ :=
    Classical.choose_spec (exists_stationary (markovMatrix_mem_rowStochastic_of_mem_Icc hp hq))
  exact ⟨h2, h0, h1⟩

/- Glynatsi and Knight's Theorem 1 with the explicit coefficients of their Eqs. (5)–(8): for
memory-one strategies `p, q ∈ [0, 1]⁴` with nonzero denominator, every stationary distribution
`v` of `M(p, q)` has `v · (R, S, T, P)` equal to the ratio. -/
theorem dotProduct_payoffX_eq_div {R S T P : ℝ} {p q v : Fin 4 → ℝ} (hp : IsStrategy p)
    (hq : IsStrategy q) (hv : IsStationary (markovMatrix p q) v)
    (hD : payoffDenominator q p ≠ 0) :
    v ⬝ᵥ payoffX R S T P = payoffNumerator R S T P q p / payoffDenominator q p := by
  have hD' : pdDet p q 1 ≠ 0 := by
    rw [pdDet_one]
    exact neg_ne_zero.mpr hD
  rw [dotProduct_eq_div_pdDet hp hq hv hD', pdDet_payoffX, pdDet_one, neg_div_neg_eq]

/- For memory-one strategies `p, q ∈ [0, 1]⁴` with nonzero denominator, the long-run payoff
is the ratio. -/
theorem longRunPayoff_eq_div {R S T P : ℝ} {p q : Fin 4 → ℝ} (hp : IsStrategy p)
    (hq : IsStrategy q) (hD : payoffDenominator q p ≠ 0) :
    longRunPayoff R S T P p q = payoffNumerator R S T P q p / payoffDenominator q p :=
  dotProduct_payoffX_eq_div hp hq (isStationary_stationaryVector hp hq) hD

/- A row-stochastic matrix with a nonzero fixed row vector of zero sum has two different
stationary distributions: the normalized positive and negative parts of the vector. -/
private theorem exists_ne_isStationary {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M ∈ rowStochastic ℝ (Fin 4)) {x : Fin 4 → ℝ} (hx : x ≠ 0) (hxM : x ᵥ* M = x)
    (hsum : ∑ i, x i = 0) : ∃ v w, IsStationary M v ∧ IsStationary M w ∧ v ≠ w := by
  set a : Fin 4 → ℝ := fun i => |x i| with ha
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j => (mem_rowStochastic.mp hM).1 i j
  -- `|x| M ≥ |x|` entrywise, and both have the same total mass, so `|x| M = |x|`.
  have hle : ∀ j, a j ≤ (a ᵥ* M) j := fun j => by
    have hj : x j = ∑ i, x i * M i j := by
      simpa [vecMul, dotProduct] using (congrFun hxM j).symm
    calc a j = |∑ i, x i * M i j| := by rw [ha, ← hj]
      _ ≤ ∑ i, |x i * M i j| := Finset.abs_sum_le_sum_abs _ _
      _ = (a ᵥ* M) j := by
        simp only [vecMul, dotProduct, ha, abs_mul, abs_of_nonneg (hM0 _ j)]
  have hmass : ∑ j, (a ᵥ* M) j = ∑ i, a i := by
    rw [← dotProduct_one, ← dotProduct_mulVec, one_vecMul_of_mem_rowStochastic hM, dotProduct_one]
  have haM : a ᵥ* M = a := by
    have h0 : ∑ j, ((a ᵥ* M) j - a j) = 0 := by
      rw [Finset.sum_sub_distrib, hmass, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hle j)).mp h0
    funext j
    exact sub_eq_zero.mp (this j (Finset.mem_univ j))
  have hs : 0 < ∑ i, a i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (abs_pos.mpr hi)
      (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))
  set s := ∑ i, a i
  refine ⟨s⁻¹ • (a + x), s⁻¹ • (a - x), ⟨?_, fun i => ?_, ?_⟩, ⟨?_, fun i => ?_, ?_⟩, ?_⟩
  · rw [smul_vecMul, add_vecMul, haM, hxM]
  · exact mul_nonneg (inv_nonneg.mpr hs.le) (by simp [ha]; linarith [neg_abs_le (x i)])
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, hsum, add_zero]
    exact inv_mul_cancel₀ hs.ne'
  · rw [smul_vecMul, sub_vecMul, haM, hxM]
  · exact mul_nonneg (inv_nonneg.mpr hs.le) (by simp [ha]; linarith [le_abs_self (x i)])
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hsum, sub_zero]
    exact inv_mul_cancel₀ hs.ne'
  · intro h
    apply hx
    have h2 := congrArg (fun w => s • w) h
    simp only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h2
    funext i
    have := congrFun h2 i
    simp only [Pi.add_apply, Pi.sub_apply] at this
    simp only [Pi.zero_apply]
    linarith

/- For memory-one strategies, the denominator is nonzero exactly when `M(p, q)` has a unique
stationary distribution. -/
theorem payoffDenominator_ne_zero_iff {p q : Fin 4 → ℝ} (hp : IsStrategy p)
    (hq : IsStrategy q) :
    payoffDenominator q p ≠ 0 ↔ ∃! v, IsStationary (markovMatrix p q) v := by
  constructor
  · intro hD
    have hD' : pdDet p q 1 ≠ 0 := by
      rw [pdDet_one]
      exact neg_ne_zero.mpr hD
    refine ⟨stationaryVector p q, isStationary_stationaryVector hp hq, fun w hw => ?_⟩
    funext i
    have h1 := dotProduct_eq_div_pdDet hp hq hw hD' (Pi.single i 1)
    have h2 := dotProduct_eq_div_pdDet hp hq (isStationary_stationaryVector hp hq) hD'
      (Pi.single i 1)
    simp only [dotProduct_single, mul_one] at h1 h2
    rw [h1, h2]
  · rintro ⟨v, hv, huniq⟩ hD
    have hdet : pdDet p q 1 = 0 := by rw [pdDet_one, hD, neg_zero]
    obtain ⟨x, hx, hxA⟩ := exists_vecMul_eq_zero_iff.mpr hdet
    have e0 : x 0 * (-1 + p 0 * q 0) + x 1 * (p 1 * q 2) + x 2 * (p 2 * q 1) +
        x 3 * (p 3 * q 3) = 0 := by
      simpa [vecMul, dotProduct, Fin.sum_univ_four] using congrFun hxA 0
    have e1 : x 0 * (-1 + p 0) + x 1 * (-1 + p 1) + x 2 * p 2 + x 3 * p 3 = 0 := by
      simpa [vecMul, dotProduct, Fin.sum_univ_four, pTilde] using congrFun hxA 1
    have e2 : x 0 * (-1 + q 0) + x 1 * q 2 + x 2 * (-1 + q 1) + x 3 * q 3 = 0 := by
      simpa [vecMul, dotProduct, Fin.sum_univ_four, qTilde] using congrFun hxA 2
    have e3 : x 0 + x 1 + x 2 + x 3 = 0 := by
      simpa [vecMul, dotProduct, Fin.sum_univ_four] using congrFun hxA 3
    have hxM : x ᵥ* markovMatrix p q = x := by
      funext j
      fin_cases j
      · simp [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix, yView]
        linear_combination e0
      · simp [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix, yView]
        linear_combination e1 - e0
      · simp [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix, yView]
        linear_combination e2 - e0
      · simp [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix, yView]
        linear_combination e0 - e1 - e2
    have hsum : ∑ i, x i = 0 := by
      simp only [Fin.sum_univ_four]
      linear_combination e3
    obtain ⟨w₁, w₂, hw₁, hw₂, hne⟩ :=
      exists_ne_isStationary (markovMatrix_mem_rowStochastic_of_mem_Icc hp hq) hx hxM hsum
    exact hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)

/-! ### Best responses -/

/-- **Candidate set for memory-one best responses.** For stage payoffs `R, S, T, P` and opponents
`q⁽¹⁾, …, q⁽ᴺ⁾` (`qs`), let `F(p) = ∑ᵢ u_{q⁽ⁱ⁾}(p)` be the total long-run payoff
(`longRunPayoff`). The candidate set `S_q` is the set of `p ∈ [0, 1]⁴` for which some set `J`
of coordinates has `p_j ∈ {0, 1}` for every `j ∈ J` and, for every coordinate `k ∉ J`, the
partial derivative of `F` in `p_k` exists at `p` and is `0`: the function
`t ↦ F(p with p_k replaced by t)` has derivative `0` at `t = p_k`. It also contains the vertices
`{0, 1}⁴`.

Source: N. E. Glynatsi and V. A. Knight, Scientific Reports 10 (2020), 17287, Theorem 2,
Eq. (11), within `[0, 1]⁴`: the source takes `p ∈ ℝ⁴`, and the restriction to `[0, 1]⁴` is this
definition's. -/
def candidateSet (R S T P : ℝ) {N : ℕ} (qs : Fin N → Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {p | IsStrategy p} ∩
    ({p | ∃ J : Finset (Fin 4), (∀ j ∈ J, p j = 0 ∨ p j = 1) ∧
        ∀ k ∉ J, HasDerivAt (fun t => ∑ i, longRunPayoff R S T P (Function.update p k t) (qs i))
          0 (p k)} ∪
      {p | ∀ j, p j = 0 ∨ p j = 1})

/- Changing one coordinate of a memory-one strategy to a value in `[0, 1]` gives one. -/
private theorem isStrategy_update {p : Fin 4 → ℝ} (hp : IsStrategy p) (k : Fin 4) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsStrategy (Function.update p k t) := by
  intro i
  rcases eq_or_ne i k with rfl | h
  · simpa using ht
  · simpa [h] using hp i

/- The quadratic form is differentiable in `p`. -/
private theorem differentiable_quadraticForm (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ)
    (c : ℝ) : Differentiable ℝ (quadraticForm A b c) := by
  unfold quadraticForm
  simp only [dotProduct, mulVec]
  fun_prop

/- Glynatsi and Knight's Theorem 2, for local maximizers: let `q⁽¹⁾, …, q⁽ᴺ⁾` be memory-one
strategies and `p* ∈ [0, 1]⁴` a local maximizer over `[0, 1]⁴` of the total long-run payoff
`∑ᵢ u_{q⁽ⁱ⁾}` such that every chain `M(p*, q⁽ⁱ⁾)` has a unique stationary distribution. Then
each coordinate `k` with `0 < p*_k < 1` has a vanishing partial derivative, so `p*` is in the
candidate set. -/
theorem mem_candidateSet_of_isLocalMaxOn {R S T P : ℝ} {N : ℕ} {qs : Fin N → Fin 4 → ℝ}
    (hqs : ∀ i, IsStrategy (qs i)) {pstar : Fin 4 → ℝ} (hp : IsStrategy pstar)
    (hmax : IsLocalMaxOn (fun p => ∑ i, longRunPayoff R S T P p (qs i)) {p | IsStrategy p}
      pstar)
    (huniq : ∀ i, ∃! v, IsStationary (markovMatrix pstar (qs i)) v) :
    pstar ∈ candidateSet R S T P qs := by
  classical
  have hD : ∀ i, payoffDenominator (qs i) pstar ≠ 0 := fun i =>
    (payoffDenominator_ne_zero_iff hp (hqs i)).2 (huniq i)
  refine ⟨hp, Or.inl ⟨Finset.univ.filter fun j => pstar j = 0 ∨ pstar j = 1,
    fun j hj => (Finset.mem_filter.mp hj).2, fun k hk => ?_⟩⟩
  have hk' : pstar k ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
    exact ⟨lt_of_le_of_ne (hp k).1 (Ne.symm hk.1), lt_of_le_of_ne (hp k).2 hk.2⟩
  set u : ℝ → Fin 4 → ℝ := Function.update pstar k with hu
  have hud : ∀ t, DifferentiableAt ℝ u t := fun t => (hasDerivAt_update pstar k t).differentiableAt
  have hNd : ∀ i t, DifferentiableAt ℝ (fun t => payoffNumerator R S T P (qs i) (u t)) t :=
    fun i t => (differentiable_quadraticForm _ _ _ _).comp t (hud t)
  have hDd : ∀ i t, DifferentiableAt ℝ (fun t => payoffDenominator (qs i) (u t)) t :=
    fun i t => (differentiable_quadraticForm _ _ _ _).comp t (hud t)
  have hupk : u (pstar k) = pstar := Function.update_eq_self k pstar
  have hev : ∀ᶠ t in 𝓝 (pstar k),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, payoffDenominator (qs i) (u t) ≠ 0 := by
    have hI : ∀ᶠ t in 𝓝 (pstar k), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhds hk'.1 hk'.2
    refine hI.and (eventually_all.mpr fun i => ?_)
    exact (hDd i (pstar k)).continuousAt.eventually_ne (by rw [hupk]; exact hD i)
  set G : ℝ → ℝ := fun t =>
    ∑ i, payoffNumerator R S T P (qs i) (u t) / payoffDenominator (qs i) (u t) with hG
  have hgG : (fun t => ∑ i, longRunPayoff R S T P (u t) (qs i)) =ᶠ[𝓝 (pstar k)] G := by
    filter_upwards [hev] with t ht
    exact Finset.sum_congr rfl fun i _ =>
      longRunPayoff_eq_div (isStrategy_update hp k (Set.Ioo_subset_Icc_self ht.1)) (hqs i)
        (ht.2 i)
  have hGd : DifferentiableAt ℝ G (pstar k) := by
    rw [hG]
    exact DifferentiableAt.fun_sum fun i _ =>
      (hNd i _).div (hDd i _) (by simpa [hupk] using hD i)
  have hgd := hGd.congr_of_eventuallyEq hgG
  have hloc : IsLocalMax (fun t => ∑ i, longRunPayoff R S T P (u t) (qs i)) (pstar k) := by
    have hbox : ∀ᶠ t in 𝓝 (pstar k), u t ∈ {p | IsStrategy p} := by
      filter_upwards [Icc_mem_nhds hk'.1 hk'.2] with t ht
      exact isStrategy_update hp k ht
    have hc := (hud (pstar k)).continuousAt
    rw [ContinuousAt, hupk] at hc
    have htend : Tendsto u (𝓝 (pstar k)) (𝓝[{p | IsStrategy p}] pstar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc, hbox⟩
    filter_upwards [htend.eventually hmax] with t ht
    simpa [hupk] using ht
  have h0 := hloc.deriv_eq_zero
  rw [← h0]
  exact hgd.hasDerivAt

/-! ### The page's statement -/

/-- **Memory-one payoffs are quadratic ratios, and best responses are candidates.** There are
`4 × 4` matrices `Q, Q̄`, symmetric with zero diagonals, vectors `c, c̄` and constants `a, ā`,
all with entries in the integer polynomials in `q₁, …, q₄, R, S, T, P` (the variables
`Sum.inl 0, …, Sum.inl 3` and `Sum.inr 0, …, Sum.inr 3`), with `a = -P q₂ + P + T q₄` and
`ā = -q₂ + q₄ + 1`, such that the following hold for all real stage payoffs `R, S, T, P` (the
prisoner's dilemma inequalities are not needed). For `q = (q₁, q₂, q₃, q₄)` (`q 0, …, q 3`) and
`p ∈ ℝ⁴`, write `num_q(p) = ½ p Q pᵀ + c · p + a` and `den_q(p) = ½ p Q̄ pᵀ + c̄ · p + ā`, with
the coefficients evaluated at `q` and the payoffs.

1. For memory-one strategies `p, q ∈ [0, 1]⁴`, `den_q(p) ≠ 0` exactly when the outcome chain
   `M(p, q)` (`markovMatrix`) has a unique stationary distribution. If `den_q(p) ≠ 0`, the
   long-run payoff `u_q(p)` (`longRunPayoff`) and `v · (R, S, T, P)`, for every stationary
   distribution `v` of `M(p, q)`, equal `num_q(p) / den_q(p)`.
2. For memory-one strategies `p` and `q⁽¹⁾, …, q⁽ᴺ⁾` with every `den_{q⁽ⁱ⁾}(p) ≠ 0`, the average
   long-run payoff `(1/N) ∑ᵢ u_{q⁽ⁱ⁾}(p)` equals
   `(1/N) ∑ᵢ num_{q⁽ⁱ⁾}(p) / den_{q⁽ⁱ⁾}(p)`.
3. For memory-one opponents `q⁽¹⁾, …, q⁽ᴺ⁾`, if `p* ∈ [0, 1]⁴` is a local maximizer of
   `∑ᵢ u_{q⁽ⁱ⁾}` over `[0, 1]⁴`, as a best response is, and every chain `M(p*, q⁽ⁱ⁾)` has a
   unique stationary distribution, then `p*` is in the candidate set `S_q` (`candidateSet`).

Source: N. E. Glynatsi and V. A. Knight, "Using a theory of mind to find best responses to
memory-one strategies", Scientific Reports 10 (2020), 17287: Eqs. (2)–(3) (the setting),
Theorem 1 with Eqs. (4)–(8) (item 1; the proof takes the coefficients of Eqs. (5)–(8)),
Eq. (9) (item 2, as a sum of ratios rather than over a common denominator) and Theorem 2 with
Eq. (11) (item 3, for best responses). The source states no uniqueness condition. That the
denominator vanishes exactly when the stationary distribution is not unique is proved here:
when it is nonzero, Press and Dyson's determinant formula fixes the stationary distribution;
when it vanishes, the positive and negative parts of a null vector of their determinant's
matrix give two. -/
theorem memoryOne_payoff_quadratic_ratio :
    ∃ (Q Qbar : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 ⊕ Fin 4) ℤ))
      (c cbar : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ℤ) (a abar : MvPolynomial (Fin 4 ⊕ Fin 4) ℤ),
      Q.IsSymm ∧ (∀ i, Q i i = 0) ∧ Qbar.IsSymm ∧ (∀ i, Qbar i i = 0) ∧
      a = -X (.inr 3) * X (.inl 1) + X (.inr 3) + X (.inr 2) * X (.inl 3) ∧
      abar = -X (.inl 1) + X (.inl 3) + 1 ∧
      ∀ R S T P : ℝ,
        let num : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun q p =>
          quadraticForm (Q.map (aeval (Sum.elim q ![R, S, T, P])))
            (fun i => aeval (Sum.elim q ![R, S, T, P]) (c i)) (aeval (Sum.elim q ![R, S, T, P]) a) p
        let den : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun q p =>
          quadraticForm (Qbar.map (aeval (Sum.elim q ![R, S, T, P])))
            (fun i => aeval (Sum.elim q ![R, S, T, P]) (cbar i))
            (aeval (Sum.elim q ![R, S, T, P]) abar) p
        (∀ p q : Fin 4 → ℝ, IsStrategy p → IsStrategy q →
          (den q p ≠ 0 ↔ ∃! v, IsStationary (markovMatrix p q) v) ∧
          (den q p ≠ 0 → longRunPayoff R S T P p q = num q p / den q p ∧
            ∀ v, IsStationary (markovMatrix p q) v →
              v ⬝ᵥ payoffX R S T P = num q p / den q p)) ∧
        (∀ (N : ℕ) (qs : Fin N → Fin 4 → ℝ) (p : Fin 4 → ℝ), IsStrategy p →
          (∀ i, IsStrategy (qs i)) → (∀ i, den (qs i) p ≠ 0) →
          1 / (N : ℝ) * ∑ i, longRunPayoff R S T P p (qs i) =
            1 / (N : ℝ) * ∑ i, num (qs i) p / den (qs i) p) ∧
        (∀ (N : ℕ) (qs : Fin N → Fin 4 → ℝ) (pstar : Fin 4 → ℝ), (∀ i, IsStrategy (qs i)) →
          IsStrategy pstar →
          IsLocalMaxOn (fun p => ∑ i, longRunPayoff R S T P p (qs i)) {p | IsStrategy p} pstar →
          (∀ i, ∃! v, IsStationary (markovMatrix pstar (qs i)) v) →
          pstar ∈ candidateSet R S T P qs) := by
  refine ⟨numeratorQ (X (.inr 0)) (X (.inr 1)) (X (.inr 2)) (X (.inr 3)) fun i => X (.inl i),
    denominatorQ fun i => X (.inl i),
    numeratorC (X (.inr 0)) (X (.inr 1)) (X (.inr 2)) (X (.inr 3)) fun i => X (.inl i),
    denominatorC fun i => X (.inl i),
    numeratorA (X (.inr 2)) (X (.inr 3)) fun i => X (.inl i),
    denominatorA fun i => X (.inl i),
    numeratorQ_isSymm _ _ _ _ _, numeratorQ_apply_self _ _ _ _ _,
    denominatorQ_isSymm _, denominatorQ_apply_self _, rfl, rfl, fun R S T P => ?_⟩
  intro num den
  have hnum : ∀ q p, num q p = payoffNumerator R S T P q p := fun q p => by
    simp only [num, payoffNumerator]
    congr 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [numeratorQ]
    · ext i
      fin_cases i <;> simp [numeratorC]
    · simp [numeratorA]
  have hden : ∀ q p, den q p = payoffDenominator q p := fun q p => by
    simp only [den, payoffDenominator]
    congr 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [denominatorQ]
    · ext i
      fin_cases i <;> simp [denominatorC]
    · simp [denominatorA]
  simp only [hnum, hden]
  refine ⟨fun p q hp hq => ⟨payoffDenominator_ne_zero_iff hp hq,
    fun hD => ⟨longRunPayoff_eq_div hp hq hD, fun v hv => dotProduct_payoffX_eq_div hp hq hv hD⟩⟩,
    fun N qs p hp hqs hD => ?_, fun N qs pstar hqs hp hmax huniq =>
    mem_candidateSet_of_isLocalMaxOn hqs hp hmax huniq⟩
  congr 1
  exact Finset.sum_congr rfl fun i _ => longRunPayoff_eq_div hp (hqs i) (hD i)

end Domains.Biology.Ecology.MemoryOneQuadraticRatio

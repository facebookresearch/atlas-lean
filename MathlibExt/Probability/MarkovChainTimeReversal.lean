/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.KolmogorovCycleNecessity
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Time reversal of a stationary finite Markov chain

For a row-stochastic matrix `P` with stationary probability vector `π`
(`π ᵥ* P = π`), the time-reversed transition matrix is
`P* i j = π j * P j i / π i` on the support of `π`. It is row-stochastic,
the support of `π` is closed under it, and it agrees with `P` on the
support if and only if detailed balance `π i * P i j = π j * P j i` holds.
The full-support case and translations into the detailed-balance
vocabulary of `KolmogorovCycleNecessity` and of the continuous-time
stationary-distribution API are included, with the matrix form of the
stationary distributions of a `StochasticMatrix`
(`StochasticMatrix.isStationary_iff`, `StochasticMatrix.existsUnique_isStationary_iff`).

When `π` has positive entries, the reversed matrix is `diag(π)⁻¹ Pᵀ diag(π)`, it fixes `π`, and it
is the conditional law of the earlier of two states with joint law `π a * P a b` given the later
one. For a vector `π` with nonzero entries and the bilinear form `⟨x, y⟩_π = xᵀ diag(π) y`, an
inner product when `π` is positive, the adjoint of any real matrix `P` is the matrix with entries
`π j * P j i / π i`, and the self-adjoint matrices are those in detailed balance with `π`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997,
  Sections 1.9 and 3.7.
-/

@[expose] public section

namespace ProbabilityTheory

open Matrix

/-- **Time reversal of a stationary finite Markov chain, general support.** Let `P` be a
row-stochastic matrix on a finite state space `ι` and let `π` be a probability vector that is
stationary for `P` (`π ᵥ* P = π`). Let `Pstar` satisfy `Pstar i j = π j * P j i / π i` on every
row `i` in the support of `π`, and have arbitrary stochastic rows off the support. Then `Pstar` is
row-stochastic, the support of `π` is closed under `Pstar`, and `Pstar` agrees with `P` on every
row in the support of `π` (`P* = P` `π`-almost everywhere) if and only if `π` and `P` are in
detailed balance: `π i * P i j = π j * P j i` for all `i j`. -/
theorem timeReversal_of_vecMul_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pstar : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hπ : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1)
    (hstat : π ᵥ* P = π)
    (hsupp : ∀ i j, π i ≠ 0 → Pstar i j = π j * P j i / π i)
    (hoff : ∀ i, π i = 0 → (∀ j, 0 ≤ Pstar i j) ∧ ∑ j, Pstar i j = 1) :
    Pstar ∈ rowStochastic ℝ ι ∧
      (∀ i j, π i ≠ 0 → Pstar i j ≠ 0 → π j ≠ 0) ∧
      ((∀ i, π i ≠ 0 → ∀ j, Pstar i j = P i j) ↔ ∀ i j, π i * P i j = π j * P j i) := by
  have hP' := Matrix.mem_rowStochastic_iff_sum.mp hP
  have hstat_i : ∀ i, (∑ k, π k * P k i) = π i := fun i => congr_fun hstat i
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_rowStochastic_iff_sum]
    constructor
    · intro i j
      by_cases hi : π i = 0
      · exact (hoff i hi).1 j
      · rw [hsupp i j hi]
        exact div_nonneg (mul_nonneg (hπ.1 j) (hP'.1 j i)) (hπ.1 i)
    · intro i
      by_cases hi : π i = 0
      · exact (hoff i hi).2
      · have hsum : ∑ j, Pstar i j = (∑ j, π j * P j i) / π i := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun j _ => hsupp i j hi)
        rw [hsum, hstat_i i, div_self hi]
  · intro i j hi hne hj
    apply hne
    rw [hsupp i j hi, hj]
    simp
  · constructor
    · intro hag i j
      by_cases hi : π i = 0
      · have hsum0 : ∑ k, π k * P k i = 0 := by rw [hstat_i i, hi]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => mul_nonneg (hπ.1 k) (hP'.1 k i))).mp hsum0
        have h0 : π j * P j i = 0 := hall j (Finset.mem_univ j)
        rw [hi, zero_mul]
        exact h0.symm
      · have h1 := hag i hi j
        have h2 := hsupp i j hi
        rw [← h1, h2, ← mul_div_assoc]
        exact mul_div_cancel_left₀ _ hi
    · intro hdb i hi j
      rw [hsupp i j hi, ← hdb i j]
      exact mul_div_cancel_left₀ _ hi

/-- **Time reversal of a stationary finite Markov chain, full support.** If `π` is a stationary
probability vector of the row-stochastic matrix `P` and `π i > 0` for every state `i`, then the
reversed matrix `P* i j = π j * P j i / π i` is row-stochastic, and `P* = P` if and only if `π`
and `P` are in detailed balance: `π i * P i j = π j * P j i` for all `i j`. -/
theorem timeReversal_of_vecMul_eq_self_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hπ : (∀ i, 0 < π i) ∧ ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) :
    Matrix.of (fun i j => π j * P j i / π i) ∈ rowStochastic ℝ ι ∧
      (Matrix.of (fun i j => π j * P j i / π i) = P ↔
        ∀ i j, π i * P i j = π j * P j i) := by
  have hπ' : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 :=
    ⟨fun i => le_of_lt (hπ.1 i), hπ.2⟩
  have hne : ∀ i, π i ≠ 0 := fun i => ne_of_gt (hπ.1 i)
  have hsupp : ∀ i j, π i ≠ 0 →
      Matrix.of (fun i j => π j * P j i / π i) i j = π j * P j i / π i :=
    fun i j _ => rfl
  have hoff : ∀ i, π i = 0 → (∀ j, 0 ≤ Matrix.of (fun i j => π j * P j i / π i) i j) ∧
      ∑ j, Matrix.of (fun i j => π j * P j i / π i) i j = 1 := by
    intro i hi
    exact absurd hi (hne i)
  obtain ⟨hstoch, -, hiff⟩ :=
    timeReversal_of_vecMul_eq_self hP hπ' hstat hsupp hoff
  refine ⟨hstoch, ?_⟩
  constructor
  · intro heq
    exact hiff.mp (fun i _ j => by rw [heq])
  · intro hdb
    apply Matrix.ext
    intro i j
    exact hiff.mpr hdb i (hne i) j

end ProbabilityTheory

namespace ProbabilityTheory

open Matrix

/-- Glue: the full-support time reversal in Atlas's matrix detailed-balance vocabulary
(`ProbabilityTheory.IsDetailedBalance`, CTMC/Stationary.lean). -/
theorem timeReversal_eq_self_iff_isDetailedBalance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {π : ι → ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (hπ : (∀ i, 0 < π i) ∧ ∑ i, π i = 1) (hstat : π ᵥ* P = π) :
    Matrix.of (fun i j => π j * P j i / π i) = P ↔ IsDetailedBalance π P :=
  (timeReversal_of_vecMul_eq_self_of_pos hP hπ hstat).2

end ProbabilityTheory

namespace ProbabilityTheory

open Matrix MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {π : ι → ℝ}

/-- **The time reversal in matrix form.** For a vector `π` with nonzero entries on a finite type
`ι` and a real matrix `P` on `ι`, the matrix with entries `π j * P j i / π i` is
`diag(π)⁻¹ Pᵀ diag(π)`.

Source: J. Keck, C. Barry, C. F. Doeller and J. Jost, PLoS Comput. Biol. 21 (2025) e1013056,
Section 4.2, Eq. (43), for the transition matrix `P` of a finite Markov chain and its stationary
distribution `π`; derived here for any `π` with nonzero entries: `diag(π)⁻¹ = diag(1 / π)`, and the
`(i, j)` entry of `diag(1 / π) Pᵀ diag(π)` is `π j * P j i / π i`. -/
theorem timeReversal_eq_inv_diagonal_mul (hπ : ∀ i, π i ≠ 0) (P : Matrix ι ι ℝ) :
    Matrix.of (fun i j => π j * P j i / π i) = (diagonal π)⁻¹ * Pᵀ * diagonal π := by
  have hinv : (diagonal π)⁻¹ = diagonal π⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hπ i))
  ext i j
  rw [hinv, mul_diagonal, diagonal_mul, transpose_apply, of_apply, Pi.inv_apply]
  ring

omit [DecidableEq ι] in
/-- **The time reversal fixes its vector.** For a vector `π` with nonzero entries on a finite type
`ι` and a real matrix `P` on `ι` whose rows sum to `1`, the matrix `P*` with entries
`π j * P j i / π i` satisfies `π ᵥ* P* = π`.

Source: J. Keck, C. Barry, C. F. Doeller and J. Jost, PLoS Comput. Biol. 21 (2025) e1013056,
Section 4.2, the sentence after Eq. (43), for the transition matrix `P` of a finite Markov chain and
its stationary distribution `π`; derived here for any `π` with nonzero entries:
`∑ i, π i * (π j * P j i / π i) = π j * ∑ i, P j i = π j`. -/
theorem vecMul_timeReversal (hπ : ∀ i, π i ≠ 0) {P : Matrix ι ι ℝ} (hP : ∀ i, ∑ j, P i j = 1) :
    π ᵥ* Matrix.of (fun i j => π j * P j i / π i) = π := by
  funext j
  simp only [vecMul, dotProduct, of_apply, mul_div_assoc']
  rw [Finset.sum_congr rfl fun i _ => mul_div_cancel_left₀ (π j * P j i) (hπ i), ← Finset.mul_sum,
    hP j, mul_one]

/-- **The time reversal is the adjoint for the weighted bilinear form.** Let `π` be a vector with
nonzero entries on a finite type `ι`, and write `⟨x, y⟩_π = xᵀ diag(π) y`, a bilinear form, an
inner product when `π` is positive. Real matrices `A` and `P` on `ι` satisfy
`⟨A x, y⟩_π = ⟨x, P y⟩_π` for all vectors `x` and `y` if and only if `A` has the entries
`π j * P j i / π i`.

Source: J. Keck, C. Barry, C. F. Doeller and J. Jost, PLoS Comput. Biol. 21 (2025) e1013056,
Section 4.2, Eqs. (46) and (47), for the transition matrix `P` of a finite Markov chain and its
stationary distribution `π`; derived here for any `π` with nonzero entries: the two sides are
`xᵀ (Aᵀ diag(π)) y` and `xᵀ (diag(π) P) y`, which agree for all `x` and `y` exactly when
`A i j * π i = π j * P j i` for all `i` and `j`. -/
theorem adjoint_iff_eq_timeReversal (hπ : ∀ i, π i ≠ 0) (A P : Matrix ι ι ℝ) :
    (∀ x y : ι → ℝ, (A *ᵥ x) ⬝ᵥ (diagonal π *ᵥ y) = x ⬝ᵥ (diagonal π *ᵥ (P *ᵥ y))) ↔
      A = Matrix.of (fun i j => π j * P j i / π i) := by
  have key : ∀ (B : Matrix ι ι ℝ) (x y : ι → ℝ),
      (B *ᵥ x) ⬝ᵥ (diagonal π *ᵥ y) = x ⬝ᵥ ((Bᵀ * diagonal π) *ᵥ y) := fun B x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x Bᵀ, vecMul_transpose]
  simp_rw [key, mulVec_mulVec]
  constructor
  · intro h
    ext i j
    have hij := h (Pi.single j 1) (Pi.single i 1)
    simp only [mulVec_single_one, single_one_dotProduct, col_apply, mul_diagonal, diagonal_mul,
      transpose_apply] at hij
    rw [of_apply, eq_div_iff (hπ i)]
    exact hij
  · rintro rfl x y
    congr 2
    ext i j
    rw [mul_diagonal, diagonal_mul, transpose_apply, of_apply, div_mul_cancel₀ _ (hπ j)]

/-- **Self-adjoint matrices are those in detailed balance.** For a vector `π` with nonzero entries
on a finite type `ι` and a real matrix `A` on `ι`, `⟨A x, y⟩_π = ⟨x, A y⟩_π` for all vectors `x`
and `y`, where `⟨x, y⟩_π = xᵀ diag(π) y`, if and only if `π i * A i j = π j * A j i` for all `i`
and `j`.

Source: derived here from `adjoint_iff_eq_timeReversal` with `P = A`. -/
theorem selfAdjoint_iff_detailedBalance (hπ : ∀ i, π i ≠ 0) (A : Matrix ι ι ℝ) :
    (∀ x y : ι → ℝ, (A *ᵥ x) ⬝ᵥ (diagonal π *ᵥ y) = x ⬝ᵥ (diagonal π *ᵥ (A *ᵥ y))) ↔
      ∀ i j, π i * A i j = π j * A j i := by
  rw [adjoint_iff_eq_timeReversal hπ, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [of_apply, eq_div_iff (hπ i), mul_comm (A i j)]

omit [DecidableEq ι] in
/-- **The time reversal is the conditional law of the earlier state.** Let `π` be a vector with
positive entries on a finite type `ι`, and `P` a matrix with nonnegative entries such that
`π ᵥ* P = π`. Let `X` and `Y` be maps from a measure space to `ι` with measurable fibres such that
`μ(X = a, Y = b) = π a * P a b` for all `a` and `b`. Then `μ(X = a | Y = b) = π a * P a b / π b`.

Source: J. Keck, C. Barry, C. F. Doeller and J. Jost, PLoS Comput. Biol. 21 (2025) e1013056,
Section 4.2, Eqs. (39)–(41), for two consecutive states of a finite Markov chain in its stationary
distribution; derived here for any such joint law: `μ(Y = b) = ∑ a, π a * P a b = π b`, and
`μ(X = a | Y = b)` is `μ(X = a, Y = b) / μ(Y = b)`. -/
theorem cond_preimage_eq_timeReversal (hπ : ∀ i, 0 < π i) {P : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hstat : π ᵥ* P = π) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ι} (hX : ∀ a, MeasurableSet (X ⁻¹' {a}))
    (hY : ∀ b, MeasurableSet (Y ⁻¹' {b}))
    (hlaw : ∀ a b, μ (X ⁻¹' {a} ∩ Y ⁻¹' {b}) = ENNReal.ofReal (π a * P a b)) (a b : ι) :
    (μ[X ⁻¹' {a} | Y ⁻¹' {b}]).toReal = π a * P a b / π b := by
  have hsum := sum_measure_preimage_singleton (μ := μ.restrict (Y ⁻¹' {b})) Finset.univ
    (fun a _ => hX a)
  simp only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ,
    Measure.restrict_apply (hX _), hlaw] at hsum
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hπ a).le (hP a b),
    show ∑ a, π a * P a b = π b from congrFun hstat b] at hsum
  rw [cond_apply (hY b), Set.inter_comm, hlaw, ← hsum, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hπ b).le, ENNReal.toReal_ofReal (mul_nonneg (hπ a).le (hP a b)),
    div_eq_inv_mul]

end ProbabilityTheory

namespace StochasticMatrix

open Matrix

/-- **Stationary distributions of a stochastic matrix in matrix form.** For a stochastic matrix
`P` on the finite state space `{0, 1, …, M}` and a probability distribution `π` on the same states,
`π` is stationary for `P` (`P.IsStationary π`) if and only if `π.val ᵥ* Matrix.of P.prob = π.val`.

Source: derived here: both say that `∑ i, π(i) P(i, j) = π(j)` for every state `j`. -/
theorem isStationary_iff {M : ℕ} {P : StochasticMatrix M} {π : Distribution M} :
    P.IsStationary π ↔ π.val ᵥ* Matrix.of P.prob = π.val :=
  ⟨fun h => funext fun j => by simpa [vecMul, dotProduct] using h j,
    fun h j => by simpa [vecMul, dotProduct] using congrFun h j⟩

/-- **Unique stationary distribution of a stochastic matrix in matrix form.** For a stochastic
matrix `P` on the finite state space `{0, 1, …, M}`, exactly one probability distribution on the
states is stationary for `P` if and only if exactly one vector `π` on the states has `π ≥ 0`,
`∑ i, π i = 1` and `π ᵥ* Matrix.of P.prob = π`.

Source: derived here, from `isStationary_iff`, as a `Distribution M` is a vector with these two
properties and is determined by its values. -/
theorem existsUnique_isStationary_iff {M : ℕ} {P : StochasticMatrix M} :
    (∃! π : Distribution M, P.IsStationary π) ↔
      ∃! π : Fin (M + 1) → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* Matrix.of P.prob = π := by
  constructor
  · rintro ⟨π, hπ, huniq⟩
    refine ⟨π.val, ⟨π.nonneg, π.sum_one, isStationary_iff.1 hπ⟩, fun w ⟨hw0, hw1, hw⟩ => ?_⟩
    exact congrArg Distribution.val (huniq ⟨w, hw0, hw1⟩ (isStationary_iff.2 hw))
  · rintro ⟨π, ⟨hπ0, hπ1, hπ⟩, huniq⟩
    refine ⟨⟨π, hπ0, hπ1⟩, isStationary_iff.2 hπ, fun w hw => ?_⟩
    obtain ⟨wv, hw0, hw1⟩ := w
    obtain rfl : wv = π := huniq wv ⟨hw0, hw1, isStationary_iff.1 hw⟩
    rfl

/-- Glue: the same statement for the `Fin (M + 1)` API of KolmogorovCycleNecessity.lean
(`StochasticMatrix`, `Distribution`, `IsStationary`, `DetailedBalance`). -/
theorem timeReversal_eq_iff_detailedBalance {M : ℕ} (P : StochasticMatrix M)
    (π : Distribution M) (hstat : P.IsStationary π) (hpos : ∀ i, 0 < π.val i) :
    Matrix.of (fun i j => π.val j * P.prob j i / π.val i) = Matrix.of P.prob ↔
      P.DetailedBalance π := by
  have hP : Matrix.of P.prob ∈ rowStochastic ℝ (Fin (M + 1)) :=
    mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩
  exact (ProbabilityTheory.timeReversal_of_vecMul_eq_self_of_pos hP ⟨hpos, π.sum_one⟩
    (isStationary_iff.1 hstat)).2

end StochasticMatrix

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.Tactic.NoncommRing
import MathlibExt.Algebra.Polynomial.SquareComposition
import MathlibExt.LinearAlgebra.Matrix.DetDerivative

/-!
# Leverrier–Faddeev recursion for the noise power spectral density

The stationary power spectral density of a linear time-invariant stochastic
system at a stable fixed point, as a rational matrix function with
inverse-free recursive coefficients.

The proof works over `ℂ[X]` with `A = iX·1 + J` and `B = −iX·1 + J`. The products
`A adj(A) = det(A)·1` and `adj(B)ᵀ Bᵀ = det(B)·1` give `A N Bᵀ = Q C` for
`N = adj(A) C adj(B)ᵀ` and `Q = det(A) det(B)`, whose coefficients obey the complex form of the
numerator recursion. Jacobi's formula for `det A` and `det B` gives
`X Q′ = n Q + X² tr M − tr(J M Jᵀ)` for `M = adj(A) adj(B)ᵀ`, whose coefficients obey the trace
recursion. The recursion's own coefficients obey the same relations, and the relations fix
their solution from the top degree down, so the recursion computes the coefficients of `N`
and `Q`. Evaluating at a real frequency `ω` turns `A⁻¹` and `B⁻¹` into adjugates over
determinants, and `det(iω·1 + J)` into the product of `μ + iω` over the eigenvalues `μ` of `J`.
-/

@[expose] public section

namespace WantedExt.Biology.NoisePowerSpectralDensityWanted

open scoped BigOperators Matrix

/-- Joint state of the descending Leverrier–Faddeev recursion at one level:
the numerator matrices `P`, `P'` (for the input covariance `C`), the
denominator matrices `Q`, `Q'` (the same recursion with `C` replaced by `1`),
and the denominator coefficients accumulated so far. -/
structure RecState (n : ℕ) where
  /-- The numerator matrix `P` at the current level. -/
  P : Matrix (Fin n) (Fin n) ℝ
  /-- The numerator matrix `P'` at the current level. -/
  P' : Matrix (Fin n) (Fin n) ℝ
  /-- The denominator matrix `Q` at the current level: `P` with `C` replaced by `1`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- The denominator matrix `Q'` at the current level: `P'` with `C` replaced by `1`. -/
  Q' : Matrix (Fin n) (Fin n) ℝ
  /-- The denominator coefficients `q_m` computed so far, indexed by `m`. -/
  qacc : ℕ → ℝ

/-- Initial state at level `n`: all matrices vanish and the only known
denominator coefficient is `qₙ = 1`. -/
noncomputable def initState (n : ℕ) : RecState n :=
  { P := 0, P' := 0, Q := 0, Q' := 0, qacc := Function.update (fun _ => 0) n 1 }

/-- One step of the descending recursion, from level `m ≥ 1` to level `m − 1`:
`P'_{m-1} = J P_m − P_m Jᵀ − J P'_m Jᵀ`, then the coefficient `q_m`, which is `1` for `m = n`,
`(n − m)⁻¹ [Tr(J Q'_{m-1}) + Tr(J Q_m Jᵀ)]` for `m < n` and `0` for `m > n`, then
`P_{m-1} = q_m C + P'_{m-1} Jᵀ − J P'_{m-1} − J P_m Jᵀ`. The matrices `Q'`, `Q` follow the same
formulas with `C` replaced by the identity. At `m = 0` the state is unchanged. Rawat and Martiniani
(Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear time-invariant
system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of
negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below
writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def descStep {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (s : RecState n) : RecState n :=
  if m = 0 then s
  else
    let Pp : Matrix (Fin n) (Fin n) ℝ := J * s.P - s.P * Jᵀ - J * s.P' * Jᵀ
    let Qq : Matrix (Fin n) (Fin n) ℝ := J * s.Q - s.Q * Jᵀ - J * s.Q' * Jᵀ
    let qm : ℝ := if m = n then 1
      else (↑(n - m) : ℝ)⁻¹ * (Matrix.trace (J * Qq) + Matrix.trace (J * s.Q * Jᵀ))
    { P := qm • C + Pp * Jᵀ - J * Pp - J * s.P * Jᵀ
      P' := Pp
      Q := qm • 1 + Qq * Jᵀ - J * Qq - J * s.Q * Jᵀ
      Q' := Qq
      qacc := Function.update s.qacc m qm }

/-- The state after `k` steps of the descending recursion from the initial state at level `n`: level
`n − k` for `k ≤ n`, together with the coefficients `q_m` for `n − k < m ≤ n`. For `k ≥ n` the state
stays at level `0`, holding `q₁, …, qₙ`. Rawat and Martiniani (Phys. Rev. Research 6 (2024), 043179,
Theorem 1) define this only for a linear time-invariant system `dx = A x dt + L dW` at a stable
fixed point, with all eigenvalues of the Jacobian `A` of negative real part and `C = L D Lᵀ` for the
diagonal noise matrix `D`; the wanted theorem below writes `A = −J`. Here `J` and `C` are arbitrary
real `n × n` matrices. -/
noncomputable def hist {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ) : ℕ → RecState n
  | 0 => initState n
  | k + 1 => descStep J C (n - k) (hist J C k)

/-- The numerator coefficient `P_α` of the descending recursion from `Pₙ = P'ₙ = 0`:
`P_{α-1} = q_α C + P'_{α-1} Jᵀ − J P'_{α-1} − J P_α Jᵀ`, with `P'_{α-1}` and `q_α` as in that
recursion, and `P_α = 0` for `α ≥ n`. It is symmetric when `C` is symmetric, as
`psd_leverrier_faddeev_recursion` states; this definition does not prove it. Rawat and Martiniani
(Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear time-invariant
system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of
negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below
writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def levP {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ) (α : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hist J C (n - α)).P

/-- The numerator coefficient `P'_α` of the descending recursion from `Pₙ = P'ₙ = 0`:
`P'_{α-1} = J P_α − P_α Jᵀ − J P'_α Jᵀ`, and `P'_α = 0` for `α ≥ n`. It is antisymmetric when `C` is
symmetric, as `psd_leverrier_faddeev_recursion` states; this definition does not prove it. Rawat and
Martiniani (Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear
time-invariant system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the
Jacobian `A` of negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted
theorem below writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def levP' {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ) (α : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hist J C (n - α)).P'

/-- The denominator auxiliary matrix `Q_α`: the recursion of `P_α` with `C` replaced by the identity
from `Qₙ = Q'ₙ = 0`, so `Q_{α-1} = q_α I + Q'_{α-1} Jᵀ − J Q'_{α-1} − J Q_α Jᵀ`, and `Q_α = 0` for
`α ≥ n`. Rawat and Martiniani (Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for
a linear time-invariant system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of
the Jacobian `A` of negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the
wanted theorem below writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def levQ {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ) (α : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hist J C (n - α)).Q

/-- The denominator auxiliary matrix `Q'_α`: the recursion of `P'_α` with `C` replaced by the
identity, from `Qₙ = Q'ₙ = 0`, so that `Q'_{α-1} = J Q_α − Q_α Jᵀ − J Q'_α Jᵀ`, and `Q'_α = 0` for
`α ≥ n`. Rawat and Martiniani (Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for
a linear time-invariant system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of
the Jacobian `A` of negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the
wanted theorem below writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def levQ' {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ) (α : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hist J C (n - α)).Q'

/-- The denominator coefficient `q_α`: `qₙ = 1`; `q_α = (n − α)⁻¹ [Tr(J Q'_{α-1}) + Tr(J Q_α Jᵀ)]`
for `1 ≤ α < n`; `q₀ = n⁻¹ Tr(J Q₀ Jᵀ)` for `n ≥ 1`, the same trace identity with `Q'₋₁ = 0` as
Rawat and Martiniani take it; `q₀ = 1` when `n = 0`; and `q_α = 0` for `α > n`. Rawat and Martiniani
(Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear time-invariant
system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of
negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below
writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def levq {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ) (α : ℕ) : ℝ :=
  if α = 0 then
    if n = 0 then 1 else (↑n : ℝ)⁻¹ * Matrix.trace (J * levQ J C 0 * Jᵀ)
  else (hist J C n).qacc α

/-- The power spectral density matrix at frequency `ω`, `S(ω) = (iωI + J)⁻¹ C (−iωI + J)⁻ᵀ`, where
the inverse of a singular matrix is taken to be `0`. Rawat and Martiniani (Phys. Rev. Research 6
(2024), 043179, Eqs. (1)–(3)) define `S(ω)` only for a linear time-invariant system
`dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of negative
real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below writes
`A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def psdMatrix {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let A : Matrix (Fin n) (Fin n) ℂ := (Complex.I * ↑ω) • 1 + J.map Complex.ofReal
  let B : Matrix (Fin n) (Fin n) ℂ := (-(Complex.I * ↑ω)) • 1 + J.map Complex.ofReal
  A⁻¹ * C.map Complex.ofReal * (B⁻¹)ᵀ

/-- The numerator `∑_{α<n} P_α ω^{2α} + iω ∑_{α<n-1} P'_α ω^{2α}` of the rational form of `S(ω)`,
where `P_α` and `P'_α` are the numerator coefficients of the descending recursion (`levP`, `levP'`).
Rawat and Martiniani (Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear
time-invariant system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the
Jacobian `A` of negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted
theorem below writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def psdNumerator {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (∑ α ∈ Finset.range n, (ω ^ (2 * α)) • levP J C α).map Complex.ofReal +
    (Complex.I * ↑ω) •
      (∑ α ∈ Finset.range (n - 1), (ω ^ (2 * α)) • levP' J C α).map Complex.ofReal

/-- The denominator `∑_{α≤n} q_α ω^{2α}` of the rational form of the power spectral density, where
`q_α` are the denominator coefficients of the descending recursion (`levq`). Rawat and Martiniani
(Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear time-invariant
system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of
negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below
writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices. -/
noncomputable def psdDenominator {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ) : ℝ :=
  ∑ α ∈ Finset.range (n + 1), levq J C α * ω ^ (2 * α)

section Proof

open Polynomial

variable {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℝ)

/-- The coefficient `q_m` that the step from level `m ≥ 1` computes from the state `s`. -/
private noncomputable def stepq (m : ℕ) (s : RecState n) : ℝ :=
  if m = n then 1
  else (↑(n - m) : ℝ)⁻¹ * (Matrix.trace (J * (J * s.Q - s.Q * Jᵀ - J * s.Q' * Jᵀ)) +
    Matrix.trace (J * s.Q * Jᵀ))

private theorem descStep_eq {m : ℕ} (hm : m ≠ 0) (s : RecState n) :
    descStep J C m s =
      { P := stepq J m s • C + (J * s.P - s.P * Jᵀ - J * s.P' * Jᵀ) * Jᵀ -
          J * (J * s.P - s.P * Jᵀ - J * s.P' * Jᵀ) - J * s.P * Jᵀ
        P' := J * s.P - s.P * Jᵀ - J * s.P' * Jᵀ
        Q := stepq J m s • 1 + (J * s.Q - s.Q * Jᵀ - J * s.Q' * Jᵀ) * Jᵀ -
          J * (J * s.Q - s.Q * Jᵀ - J * s.Q' * Jᵀ) - J * s.Q * Jᵀ
        Q' := J * s.Q - s.Q * Jᵀ - J * s.Q' * Jᵀ
        qacc := Function.update s.qacc m (stepq J m s) } := by
  simp only [descStep, hm, ite_false, stepq]

private theorem hist_succ (k : ℕ) : hist J C (k + 1) = descStep J C (n - k) (hist J C k) := rfl

private theorem hist_sub {α : ℕ} (hα : α < n) :
    hist J C (n - α) = descStep J C (α + 1) (hist J C (n - (α + 1))) := by
  have h : n - α = n - (α + 1) + 1 := by omega
  rw [h, hist_succ]
  congr 1
  omega

private theorem hist_of_le {α : ℕ} (hα : n ≤ α) : hist J C (n - α) = initState n := by
  rw [Nat.sub_eq_zero_of_le hα]
  rfl

private theorem levP_of_le {α : ℕ} (hα : n ≤ α) : levP J C α = 0 := by
  simp [levP, hist_of_le J C hα, initState]

private theorem levP'_of_le {α : ℕ} (hα : n ≤ α) : levP' J C α = 0 := by
  simp [levP', hist_of_le J C hα, initState]

private theorem levQ_of_le {α : ℕ} (hα : n ≤ α) : levQ J C α = 0 := by
  simp [levQ, hist_of_le J C hα, initState]

private theorem levQ'_of_le {α : ℕ} (hα : n ≤ α) : levQ' J C α = 0 := by
  simp [levQ', hist_of_le J C hα, initState]

/-- Every step leaves the accumulated coefficients above level `n` at `0`. -/
private theorem hist_qacc_of_lt (k : ℕ) {m : ℕ} (hm : n < m) : (hist J C k).qacc m = 0 := by
  induction k with
  | zero => simp [hist, initState, Function.update, hm.ne']
  | succ k ih =>
    rw [hist_succ]
    by_cases h0 : n - k = 0
    · rw [h0]
      simpa [descStep] using ih
    · rw [descStep_eq J C h0]
      have : m ≠ n - k := by omega
      simpa [Function.update, this] using ih

/-- Once the step from level `α + 1` has run, later steps leave `q_{α+1}` alone. -/
private theorem hist_qacc_stable {α : ℕ} (j : ℕ) :
    (hist J C (n - α + j)).qacc (α + 1) = (hist J C (n - α)).qacc (α + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, hist_succ]
    by_cases h0 : n - (n - α + j) = 0
    · rw [h0]
      simpa [descStep] using ih
    · rw [descStep_eq J C h0]
      have : α + 1 ≠ n - (n - α + j) := by omega
      simpa [Function.update, this] using ih

private theorem levq_succ {α : ℕ} (hα : α < n) :
    levq J C (α + 1) = stepq J (α + 1) (hist J C (n - (α + 1))) := by
  have h1 : (hist J C n).qacc (α + 1) = (hist J C (n - α)).qacc (α + 1) := by
    have := hist_qacc_stable J C (α := α) α
    rwa [Nat.sub_add_cancel hα.le] at this
  simp only [levq, Nat.succ_ne_zero, ite_false, h1, hist_sub J C hα,
    descStep_eq J C (Nat.succ_ne_zero α), Function.update_self]

private theorem levq_of_lt {α : ℕ} (hα : n < α) : levq J C α = 0 := by
  have h0 : α ≠ 0 := by omega
  simp [levq, h0, hist_qacc_of_lt J C n hα]

private theorem levP'_rec {β : ℕ} (hβ : β < n) :
    levP' J C β = J * levP J C (β + 1) - levP J C (β + 1) * Jᵀ -
      J * levP' J C (β + 1) * Jᵀ := by
  simp only [levP', levP, hist_sub J C hβ, descStep_eq J C (Nat.succ_ne_zero β)]

private theorem levP_rec {β : ℕ} (hβ : β < n) :
    levP J C β = levq J C (β + 1) • C + levP' J C β * Jᵀ -
      J * levP' J C β - J * levP J C (β + 1) * Jᵀ := by
  rw [levP'_rec J C hβ, levq_succ J C hβ]
  simp only [levP', levP, hist_sub J C hβ, descStep_eq J C (Nat.succ_ne_zero β)]

private theorem levQ'_rec {β : ℕ} (hβ : β < n) :
    levQ' J C β = J * levQ J C (β + 1) - levQ J C (β + 1) * Jᵀ -
      J * levQ' J C (β + 1) * Jᵀ := by
  simp only [levQ', levQ, hist_sub J C hβ, descStep_eq J C (Nat.succ_ne_zero β)]

private theorem levQ_rec {β : ℕ} (hβ : β < n) :
    levQ J C β = levq J C (β + 1) • 1 + levQ' J C β * Jᵀ -
      J * levQ' J C β - J * levQ J C (β + 1) * Jᵀ := by
  rw [levQ'_rec J C hβ, levq_succ J C hβ]
  simp only [levQ', levQ, hist_sub J C hβ, descStep_eq J C (Nat.succ_ne_zero β)]

private theorem levq_top : levq J C n = 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [levq]
  · obtain ⟨α, rfl⟩ : ∃ α, n = α + 1 := ⟨n - 1, by omega⟩
    rw [levq_succ J C (Nat.lt_succ_self α)]
    simp [stepq]

private theorem levq_formula {α : ℕ} (hα : α < n) (h0 : α ≠ 0) :
    levq J C α = (↑(n - α) : ℝ)⁻¹ *
      (Matrix.trace (J * levQ' J C (α - 1)) + Matrix.trace (J * levQ J C α * Jᵀ)) := by
  obtain ⟨β, rfl⟩ : ∃ β, α = β + 1 := ⟨α - 1, by omega⟩
  rw [levq_succ J C (by omega : β < n), Nat.add_sub_cancel, levQ'_rec J C (by omega : β < n)]
  simp only [stepq, hα.ne, ite_false, levQ, levQ']


/-- Each `P` is symmetric and each `P'` antisymmetric when `C` is symmetric, and each `Q` is
symmetric and each `Q'` antisymmetric. -/
private theorem hist_symm (hC : C.IsSymm) (k : ℕ) :
    ((hist J C k).P)ᵀ = (hist J C k).P ∧ ((hist J C k).P')ᵀ = -(hist J C k).P' ∧
    ((hist J C k).Q)ᵀ = (hist J C k).Q ∧ ((hist J C k).Q')ᵀ = -(hist J C k).Q' := by
  induction k with
  | zero => simp [hist, initState]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [hist_succ]
    by_cases h0 : n - k = 0
    · rw [h0]
      simpa [descStep] using ⟨h1, h2, h3, h4⟩
    · rw [descStep_eq J C h0]
      have hC' : Cᵀ = C := hC
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_one, h1, h2, h3, h4,
        hC']
      refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring




/-- Coefficient `k` of a matrix of polynomials, entrywise. -/
private noncomputable def cf (M : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (M i j).coeff k

private theorem cf_add (M N : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) :
    cf (M + N) k = cf M k + cf N k := by
  ext i j; simp [cf]

private theorem cf_sub (M N : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) :
    cf (M - N) k = cf M k - cf N k := by
  ext i j; simp [cf]

private theorem cf_C_mul (K : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) :
    cf (K.map Polynomial.C * M) k = K * cf M k := by
  ext i j; simp [cf, Matrix.mul_apply, coeff_C_mul]

private theorem cf_mul_C (K : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) :
    cf (M * K.map Polynomial.C) k = cf M k * K := by
  ext i j; simp [cf, Matrix.mul_apply, coeff_mul_C]

private theorem cf_CX_smul (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) :
    cf ((Polynomial.C c * X) • M) (k + 1) = c • cf M k := by
  ext i j; simp [cf, mul_assoc, coeff_C_mul, coeff_X_mul]

private theorem cf_X_sq_smul (M : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) :
    cf ((X ^ 2 : ℂ[X]) • M) (k + 2) = cf M k := by
  ext i j; simp [cf, coeff_X_pow_mul']

private theorem cf_poly_smul (p : ℂ[X]) (K : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    cf (p • K.map Polynomial.C) k = p.coeff k • K := by
  ext i j; simp [cf, coeff_mul_C]

/-- `iX·1 + J` over `ℂ[X]`. -/
private noncomputable def matA (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ[X] :=
  (Polynomial.C Complex.I * X) • 1 + J.map Polynomial.C

/-- `−iX·1 + J` over `ℂ[X]`. -/
private noncomputable def matB (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ[X] :=
  (Polynomial.C (-Complex.I) * X) • 1 + J.map Polynomial.C

/-- `det(iX·1 + J) det(−iX·1 + J)`. -/
private noncomputable def polyQ (J : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] := (matA J).det * (matB J).det

/-- `adj(iX·1 + J) K adj(−iX·1 + J)ᵀ`. -/
private noncomputable def matN (J K : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ[X] :=
  (matA J).adjugate * K.map Polynomial.C * (matB J).adjugateᵀ

private theorem matA_mul_matN_mul (J K : Matrix (Fin n) (Fin n) ℂ) :
    matA J * matN J K * (matB J)ᵀ = polyQ J • K.map Polynomial.C := by
  have hA := Matrix.mul_adjugate (matA J)
  have hB : (matB J).adjugateᵀ * (matB J)ᵀ = (matB J).det • 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul, Matrix.transpose_one]
  calc matA J * matN J K * (matB J)ᵀ
      = (matA J * (matA J).adjugate) * K.map Polynomial.C *
          ((matB J).adjugateᵀ * (matB J)ᵀ) := by simp only [matN, Matrix.mul_assoc]
    _ = polyQ J • K.map Polynomial.C := by
      rw [hA, hB, polyQ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, mul_comm]

/-- The coefficient recursion of `N`: coefficient `k + 2` of `A N Bᵀ = Q K`. -/
private theorem cf_matN_rec (J K : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    cf (matN J K) k = (polyQ J).coeff (k + 2) • K -
      Complex.I • (cf (matN J K) (k + 1) * Jᵀ - J * cf (matN J K) (k + 1)) -
      J * cf (matN J K) (k + 2) * Jᵀ := by
  have h := congrArg (fun M => cf M (k + 2)) (matA_mul_matN_mul J K)
  have hexp : matA J * matN J K * (matB J)ᵀ =
      (X ^ 2 : ℂ[X]) • matN J K +
        (Polynomial.C Complex.I * X) • (matN J K * Jᵀ.map Polynomial.C) +
        (Polynomial.C (-Complex.I) * X) • (J.map Polynomial.C * matN J K) +
        J.map Polynomial.C * matN J K * Jᵀ.map Polynomial.C := by
    simp only [matA, matB, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_map, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, Matrix.mul_assoc]
    have : Polynomial.C (-Complex.I) * X * (Polynomial.C Complex.I * X) = (X ^ 2 : ℂ[X]) := by
      rw [show Polynomial.C (-Complex.I) * X * (Polynomial.C Complex.I * X) =
        Polynomial.C (-Complex.I * Complex.I) * X ^ 2 by rw [Polynomial.C_mul]; ring]
      simp
    rw [this]
    abel
  rw [hexp, cf_add, cf_add, cf_add, cf_X_sq_smul, cf_poly_smul,
    show k + 2 = (k + 1) + 1 from rfl, cf_CX_smul, cf_CX_smul, cf_mul_C, cf_C_mul,
    cf_mul_C, cf_C_mul] at h
  rw [show k + 2 = k + 1 + 1 from rfl]
  generalize cf (matN J K) k = a at h ⊢
  generalize cf (matN J K) (k + 1) = b at h ⊢
  generalize cf (matN J K) (k + 1 + 1) = c at h ⊢
  generalize (polyQ J).coeff (k + 1 + 1) = q at h ⊢
  rw [← h]
  simp only [smul_sub, neg_smul, Matrix.mul_assoc]
  abel


private theorem derivative_det_matA (J : Matrix (Fin n) (Fin n) ℂ) :
    derivative (matA J).det = Polynomial.C Complex.I * Matrix.trace (matA J).adjugate := by
  rw [Matrix.derivative_det_eq_trace_adjugate_mul]
  have : (Matrix.of fun i j => derivative (matA J i j)) =
      Polynomial.C Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ[X]) := by
    ext i j
    by_cases h : i = j <;> simp [matA, h, Matrix.one_apply]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

private theorem derivative_det_matB (J : Matrix (Fin n) (Fin n) ℂ) :
    derivative (matB J).det = Polynomial.C (-Complex.I) * Matrix.trace (matB J).adjugate := by
  rw [Matrix.derivative_det_eq_trace_adjugate_mul]
  have : (Matrix.of fun i j => derivative (matB J i j)) =
      Polynomial.C (-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ[X]) := by
    ext i j
    by_cases h : i = j <;> simp [matB, h, Matrix.one_apply]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

/-- Jacobi's formula for `Q = det A det B`, in the form the trace recursion uses. -/
private theorem jacobi_identity (J : Matrix (Fin n) (Fin n) ℂ) :
    X * derivative (polyQ J) = (n : ℂ[X]) * polyQ J + X ^ 2 * Matrix.trace (matN J 1) -
      Matrix.trace (J.map Polynomial.C * matN J 1 * (J.map Polynomial.C)ᵀ) := by
  set a := matA J with ha
  set b := matB J with hb
  have hJa : J.map Polynomial.C * a.adjugate =
      a.det • 1 - (Polynomial.C Complex.I * X) • a.adjugate := by
    have : J.map Polynomial.C = a - (Polynomial.C Complex.I * X) • 1 := by
      simp [ha, matA]
    rw [this, Matrix.sub_mul, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have hJb : b.adjugateᵀ * (J.map Polynomial.C)ᵀ =
      b.det • 1 - (Polynomial.C (-Complex.I) * X) • b.adjugateᵀ := by
    have : J.map Polynomial.C = b - (Polynomial.C (-Complex.I) * X) • 1 := by
      simp [hb, matB]
    rw [← Matrix.transpose_mul, this, Matrix.sub_mul, Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one]
  have hM : matN J 1 = a.adjugate * b.adjugateᵀ := by
    simp [matN, ha, hb]
  have hprod : J.map Polynomial.C * matN J 1 * (J.map Polynomial.C)ᵀ =
      (a.det • 1 - (Polynomial.C Complex.I * X) • a.adjugate) *
        (b.det • 1 - (Polynomial.C (-Complex.I) * X) • b.adjugateᵀ) := by
    rw [hM, ← hJa, ← hJb]
    simp only [Matrix.mul_assoc]
  have hI : (Polynomial.C Complex.I * X) * (Polynomial.C (-Complex.I) * X) = (X ^ 2 : ℂ[X]) := by
    rw [show (Polynomial.C Complex.I * X) * (Polynomial.C (-Complex.I) * X) =
      Polynomial.C (Complex.I * -Complex.I) * X ^ 2 by rw [Polynomial.C_mul]; ring]
    simp
  rw [hprod, polyQ, derivative_mul, derivative_det_matA, derivative_det_matB, hM]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_transpose, smul_eq_mul, Fintype.card_fin, ← ha, ← hb]
  linear_combination (Matrix.trace (a.adjugate * b.adjugateᵀ)) * hI


private theorem trace_coeff (M : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) :
    (Matrix.trace M).coeff k = Matrix.trace (cf M k) := by
  simp [Matrix.trace, cf]

private theorem cf_conj (J : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) :
    cf (J.map Polynomial.C * M * (J.map Polynomial.C)ᵀ) k = J * cf M k * Jᵀ := by
  rw [← Matrix.transpose_map, cf_mul_C, cf_C_mul]

/-- Coefficient `k + 2` of Jacobi's formula. -/
private theorem trace_rec_true (J : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ((k : ℂ) + 2) * (polyQ J).coeff (k + 2) = (n : ℂ) * (polyQ J).coeff (k + 2) +
      Matrix.trace (cf (matN J 1) k) - Matrix.trace (J * cf (matN J 1) (k + 2) * Jᵀ) := by
  have h := congrArg (fun p : ℂ[X] => p.coeff (k + 2)) (jacobi_identity J)
  simp only [coeff_sub, coeff_add, coeff_X_pow_mul, trace_coeff, cf_conj] at h
  rw [show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, coeff_derivative,
    show ((n : ℂ[X]) * polyQ J).coeff (k + 1 + 1) = (n : ℂ) * (polyQ J).coeff (k + 1 + 1)
      by rw [← Polynomial.C_eq_natCast, coeff_C_mul]] at h
  push_cast at h
  rw [show k + 2 = k + 1 + 1 from rfl]
  linear_combination h

/-- Coefficient `0` of Jacobi's formula. -/
private theorem trace_rec_true_zero (J : Matrix (Fin n) (Fin n) ℂ) :
    (n : ℂ) * (polyQ J).coeff 0 = Matrix.trace (J * cf (matN J 1) 0 * Jᵀ) := by
  have h := congrArg (fun p : ℂ[X] => p.coeff 0) (jacobi_identity J)
  simp only [coeff_sub, coeff_add, coeff_X_mul_zero, coeff_X_pow_mul', trace_coeff, cf_conj]
    at h
  rw [show ((n : ℂ[X]) * polyQ J).coeff 0 = (n : ℂ) * (polyQ J).coeff 0
    by rw [← Polynomial.C_eq_natCast, coeff_C_mul]] at h
  simp at h
  linear_combination -h

private theorem map_matA (J : Matrix (Fin n) (Fin n) ℂ) :
    (Polynomial.compRingHom (-X)).mapMatrix (matA J) = matB J := by
  ext i j
  by_cases h : i = j <;> simp [matA, matB, h]

private theorem map_matB (J : Matrix (Fin n) (Fin n) ℂ) :
    (Polynomial.compRingHom (-X)).mapMatrix (matB J) = matA J := by
  ext i j
  by_cases h : i = j <;> simp [matA, matB, h]

private theorem polyQ_comp_neg_X (J : Matrix (Fin n) (Fin n) ℂ) :
    (polyQ J).comp (-X) = polyQ J := by
  have hA := RingHom.map_det (Polynomial.compRingHom (-X)) (matA J)
  have hB := RingHom.map_det (Polynomial.compRingHom (-X)) (matB J)
  rw [map_matA, coe_compRingHom_apply] at hA
  rw [map_matB, coe_compRingHom_apply] at hB
  rw [polyQ, mul_comp, hA, hB, mul_comm]

private theorem polyQ_coeff_odd (J : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : Odd k) :
    (polyQ J).coeff k = 0 := by
  rw [← Polynomial.expand_contract_of_comp_neg_X_eq (polyQ_comp_neg_X J),
    Polynomial.coeff_expand two_pos]
  split_ifs with h
  · exact absurd (even_iff_two_dvd.mpr h) (Nat.not_even_iff_odd.mpr hk)
  · rfl

private theorem matA_eq (J : Matrix (Fin n) (Fin n) ℂ) :
    matA J = Polynomial.C Complex.I • Matrix.charmatrix (Complex.I • J) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [matA, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.map_apply,
      Matrix.charmatrix_apply_eq, smul_eq_mul, mul_one]
    rw [mul_sub, ← Polynomial.C_mul, ← mul_assoc, Complex.I_mul_I]
    simp
  · simp only [matA, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, Matrix.map_apply,
      Matrix.charmatrix_apply_ne _ _ _ h, smul_eq_mul, mul_zero, zero_add]
    rw [mul_neg, ← Polynomial.C_mul, ← mul_assoc, Complex.I_mul_I]
    simp

private theorem matB_eq (J : Matrix (Fin n) (Fin n) ℂ) :
    matB J = Polynomial.C (-Complex.I) • Matrix.charmatrix ((-Complex.I) • J) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [matB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.map_apply,
      Matrix.charmatrix_apply_eq, smul_eq_mul, mul_one]
    rw [mul_sub, ← Polynomial.C_mul, ← mul_assoc, neg_mul_neg, Complex.I_mul_I]
    simp
  · simp only [matB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, Matrix.map_apply,
      Matrix.charmatrix_apply_ne _ _ _ h, smul_eq_mul, mul_zero, zero_add]
    rw [mul_neg, ← Polynomial.C_mul, ← mul_assoc, neg_mul_neg, Complex.I_mul_I]
    simp

private theorem polyQ_eq (J : Matrix (Fin n) (Fin n) ℂ) :
    polyQ J = (Complex.I • J).charpoly * ((-Complex.I) • J).charpoly := by
  rw [polyQ, matA_eq, matB_eq, Matrix.det_smul, Matrix.det_smul, ← Matrix.charpoly,
    ← Matrix.charpoly, Fintype.card_fin]
  have h1 : (Polynomial.C Complex.I) ^ n * (Polynomial.C (-Complex.I)) ^ n = 1 := by
    rw [← mul_pow, ← Polynomial.C_mul]
    simp
  linear_combination (Complex.I • J).charpoly * ((-Complex.I) • J).charpoly * h1

private theorem polyQ_monic (J : Matrix (Fin n) (Fin n) ℂ) : (polyQ J).Monic := by
  rw [polyQ_eq]
  exact (Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)

private theorem polyQ_natDegree (J : Matrix (Fin n) (Fin n) ℂ) : (polyQ J).natDegree = 2 * n := by
  rw [polyQ_eq, (Matrix.charpoly_monic _).natDegree_mul (Matrix.charpoly_monic _),
    Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  ring

private theorem polyQ_coeff_top (J : Matrix (Fin n) (Fin n) ℂ) : (polyQ J).coeff (2 * n) = 1 := by
  rw [← polyQ_natDegree J]
  exact polyQ_monic J

private theorem polyQ_coeff_of_lt (J : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 2 * n < k) :
    (polyQ J).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [polyQ_natDegree]; exact hk)

/-- `N` has degree at most `2n − 2`. -/
private theorem cf_matN_of_le (J K : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 2 * n ≤ k + 1) :
    cf (matN J K) k = 0 := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ k, D < k → cf (matN J K) k = 0 := by
    refine ⟨(matPolyEquiv (matN J K)).natDegree, fun k hk => ?_⟩
    ext i j
    rw [show cf (matN J K) k i j = (matPolyEquiv (matN J K)).coeff k i j from
      (matPolyEquiv_coeff_apply _ _ _ _).symm, coeff_eq_zero_of_natDegree_lt hk]
  suffices h : ∀ t k, D < k + t → 2 * n ≤ k + 1 → cf (matN J K) k = 0 from
    h (D + 1) k (by omega) hk
  intro t
  induction t with
  | zero => intro k h1 _; exact hD k (by omega)
  | succ t ih =>
    intro k h1 h2
    rw [cf_matN_rec, ih (k + 1) (by omega) (by omega), ih (k + 2) (by omega) (by omega),
      polyQ_coeff_of_lt J (by omega)]
    simp


/-! ### Uniqueness of the descending recursion -/

/-- The denominator coefficients and the `C = 1` numerator are fixed by the recursion, the trace
relation at even indices and the top conditions. -/
private theorem unique_q (Jc : Matrix (Fin n) (Fin n) ℂ) (m m' : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (q q' : ℕ → ℂ)
    (hm : ∀ k, 2 * n ≤ k + 1 → m k = 0) (hm' : ∀ k, 2 * n ≤ k + 1 → m' k = 0)
    (hq : q (2 * n) = 1) (hq' : q' (2 * n) = 1)
    (hql : ∀ k, 2 * n < k → q k = 0) (hql' : ∀ k, 2 * n < k → q' k = 0)
    (hqo : ∀ k, Odd k → q k = 0) (hqo' : ∀ k, Odd k → q' k = 0)
    (hR : ∀ k, m k = q (k + 2) • 1 - Complex.I • (m (k + 1) * Jcᵀ - Jc * m (k + 1)) -
      Jc * m (k + 2) * Jcᵀ)
    (hR' : ∀ k, m' k = q' (k + 2) • 1 - Complex.I • (m' (k + 1) * Jcᵀ - Jc * m' (k + 1)) -
      Jc * m' (k + 2) * Jcᵀ)
    (hT : ∀ k : ℕ, Even k → ((k : ℂ) + 2) * q (k + 2) = (n : ℂ) * q (k + 2) +
      Matrix.trace (m k) - Matrix.trace (Jc * m (k + 2) * Jcᵀ))
    (hT' : ∀ k : ℕ, Even k → ((k : ℂ) + 2) * q' (k + 2) = (n : ℂ) * q' (k + 2) +
      Matrix.trace (m' k) - Matrix.trace (Jc * m' (k + 2) * Jcᵀ))
    (hT0 : (n : ℂ) * q 0 = Matrix.trace (Jc * m 0 * Jcᵀ))
    (hT0' : (n : ℂ) * q' 0 = Matrix.trace (Jc * m' 0 * Jcᵀ)) :
    m = m' ∧ q = q' := by
  -- `(k + 2 - 2n) q_{k+2}` is a trace expression in `m (k + 1)` and `m (k + 2)`.
  have key : ∀ (m : ℕ → Matrix (Fin n) (Fin n) ℂ) (q : ℕ → ℂ),
      (∀ k, m k = q (k + 2) • 1 - Complex.I • (m (k + 1) * Jcᵀ - Jc * m (k + 1)) -
        Jc * m (k + 2) * Jcᵀ) →
      (∀ k : ℕ, Even k → ((k : ℂ) + 2) * q (k + 2) = (n : ℂ) * q (k + 2) +
        Matrix.trace (m k) - Matrix.trace (Jc * m (k + 2) * Jcᵀ)) →
      ∀ k : ℕ, Even k → ((k : ℂ) + 2 - 2 * n) * q (k + 2) =
        -(Complex.I * (Matrix.trace (m (k + 1) * Jcᵀ) - Matrix.trace (Jc * m (k + 1)))) -
          2 * Matrix.trace (Jc * m (k + 2) * Jcᵀ) := by
    intro m q hR hT k hk
    have h1 := hT k hk
    have h2 := congrArg Matrix.trace (hR k)
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul] at h2
    rw [h2] at h1
    linear_combination h1
  have step : ∀ t K, K + t = 2 * n →
      (∀ j, K ≤ j → m j = m' j) ∧ (∀ j, K + 2 ≤ j → q j = q' j) := by
    intro t
    induction t with
    | zero =>
      intro K hK
      refine ⟨fun j hj => by rw [hm j (by omega), hm' j (by omega)], fun j hj => ?_⟩
      rw [hql j (by omega), hql' j (by omega)]
    | succ t ih =>
      intro K hK
      obtain ⟨ih1, ih2⟩ := ih (K + 1) (by omega)
      have hq2 : q (K + 2) = q' (K + 2) := by
        rcases Nat.even_or_odd K with he | ho
        · by_cases htop : K + 2 = 2 * n
          · rw [htop, hq, hq']
          · have e1 := key m q hR hT K he
            have e2 := key m' q' hR' hT' K he
            rw [ih1 (K + 1) (by omega), ih1 (K + 2) (by omega)] at e1
            have hne : ((K : ℂ) + 2 - 2 * n) ≠ 0 := by
              have : ((K + 2 : ℕ) : ℂ) ≠ ((2 * n : ℕ) : ℂ) := by exact_mod_cast htop
              push_cast at this
              exact sub_ne_zero.mpr this
            exact mul_left_cancel₀ hne (e1.trans e2.symm)
        · rw [hqo _ (by rcases ho with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩),
            hqo' _ (by rcases ho with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩)]
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · rw [hR, hR', hq2, ih1 (K + 1) (by omega), ih1 (K + 2) (by omega)]
        · exact ih1 j hlt
      · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact hq2
        · exact ih2 j (by omega)
  obtain ⟨h1, h2⟩ := step (2 * n) 0 (by omega)
  have hmm : m = m' := funext fun j => h1 j (Nat.zero_le j)
  refine ⟨hmm, funext fun j => ?_⟩
  rcases j with _ | _ | j
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.mul_zero] at hq hq'
      rw [hq, hq']
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      apply mul_left_cancel₀ hn'
      rw [hT0, hT0', hmm]
  · rw [hqo 1 odd_one, hqo' 1 odd_one]
  · exact h2 (j + 2) (by omega)

/-- The numerator coefficients are fixed by the recursion and the degree bound. -/
private theorem unique_N (Jc K : Matrix (Fin n) (Fin n) ℂ) (m m' : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (q : ℕ → ℂ)
    (hm : ∀ k, 2 * n ≤ k + 1 → m k = 0) (hm' : ∀ k, 2 * n ≤ k + 1 → m' k = 0)
    (hR : ∀ k, m k = q (k + 2) • K - Complex.I • (m (k + 1) * Jcᵀ - Jc * m (k + 1)) -
      Jc * m (k + 2) * Jcᵀ)
    (hR' : ∀ k, m' k = q (k + 2) • K - Complex.I • (m' (k + 1) * Jcᵀ - Jc * m' (k + 1)) -
      Jc * m' (k + 2) * Jcᵀ) :
    m = m' := by
  have step : ∀ t K', K' + t = 2 * n → ∀ j, K' ≤ j → m j = m' j := by
    intro t
    induction t with
    | zero => intro K' hK j hj; rw [hm j (by omega), hm' j (by omega)]
    | succ t ih =>
      intro K' hK j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rw [hR, hR', ih (K' + 1) (by omega) (K' + 1) le_rfl,
          ih (K' + 1) (by omega) (K' + 2) (by omega)]
      · exact ih (K' + 1) (by omega) j hlt
  exact funext fun j => step (2 * n) 0 (by omega) j (Nat.zero_le j)

/-! ### The recursion's coefficients as complex sequences -/

/-- The complexification of a real matrix, as a ring homomorphism. -/
private noncomputable abbrev ofR : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix

/-- `Matrix.transpose_map` for `ofR`. -/
private theorem ofR_transpose (M : Matrix (Fin n) (Fin n) ℝ) : ofR Mᵀ = (ofR M)ᵀ :=
  Matrix.transpose_map

/-- `Matrix.map_smul'` for `ofR`. -/
private theorem ofR_smul (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ofR (r • M) = (r : ℂ) • ofR M :=
  Matrix.map_smul' _ r M fun a b => Complex.ofReal_mul a b

/-- The numerator coefficients of the recursion: `P_β` at `X^{2β}` and `i P'_β` at `X^{2β+1}`. -/
private noncomputable def algN (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  if Even k then ofR (levP J C (k / 2)) else Complex.I • ofR (levP' J C (k / 2))

/-- The `C = 1` numerator coefficients of the recursion. -/
private noncomputable def algM (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  if Even k then ofR (levQ J C (k / 2)) else Complex.I • ofR (levQ' J C (k / 2))

/-- The denominator coefficients of the recursion: `q_β` at `X^{2β}`. -/
private noncomputable def algq (k : ℕ) : ℂ := if Even k then (levq J C (k / 2) : ℂ) else 0

private theorem algN_even (β : ℕ) : algN J C (2 * β) = ofR (levP J C β) := by
  simp [algN, Nat.mul_div_cancel_left β two_pos]

private theorem algN_odd (β : ℕ) : algN J C (2 * β + 1) = Complex.I • ofR (levP' J C β) := by
  simp [algN, show (2 * β + 1) / 2 = β by omega]

private theorem algM_even (β : ℕ) : algM J C (2 * β) = ofR (levQ J C β) := by
  simp [algM, Nat.mul_div_cancel_left β two_pos]

private theorem algM_odd (β : ℕ) : algM J C (2 * β + 1) = Complex.I • ofR (levQ' J C β) := by
  simp [algM, show (2 * β + 1) / 2 = β by omega]

private theorem algq_even (β : ℕ) : algq J C (2 * β) = levq J C β := by
  simp [algq, Nat.mul_div_cancel_left β two_pos]

private theorem algq_odd {k : ℕ} (hk : Odd k) : algq J C k = 0 := by
  simp [algq, Nat.not_even_iff_odd.mpr hk]

private theorem levP'_pred (hn : 0 < n) : levP' J C (n - 1) = 0 := by
  rw [levP'_rec J C (by omega), Nat.sub_add_cancel hn, levP_of_le J C le_rfl,
    levP'_of_le J C le_rfl]
  simp

private theorem levQ'_pred (hn : 0 < n) : levQ' J C (n - 1) = 0 := by
  rw [levQ'_rec J C (by omega), Nat.sub_add_cancel hn, levQ_of_le J C le_rfl,
    levQ'_of_le J C le_rfl]
  simp

private theorem algN_of_le {k : ℕ} (hk : 2 * n ≤ k + 1) : algN J C k = 0 := by
  rcases Nat.even_or_odd' k with ⟨β, rfl | rfl⟩
  · rw [algN_even, levP_of_le J C (by omega), map_zero]
  · rw [algN_odd]
    rcases Nat.lt_or_ge β n with h | h
    · rw [show β = n - 1 by omega, levP'_pred J C (by omega), map_zero, smul_zero]
    · rw [levP'_of_le J C h, map_zero, smul_zero]

private theorem algM_of_le {k : ℕ} (hk : 2 * n ≤ k + 1) : algM J C k = 0 := by
  rcases Nat.even_or_odd' k with ⟨β, rfl | rfl⟩
  · rw [algM_even, levQ_of_le J C (by omega), map_zero]
  · rw [algM_odd]
    rcases Nat.lt_or_ge β n with h | h
    · rw [show β = n - 1 by omega, levQ'_pred J C (by omega), map_zero, smul_zero]
    · rw [levQ'_of_le J C h, map_zero, smul_zero]

private theorem algq_top : algq J C (2 * n) = 1 := by
  rw [algq_even, levq_top]
  simp

private theorem algq_of_lt {k : ℕ} (hk : 2 * n < k) : algq J C k = 0 := by
  rcases Nat.even_or_odd' k with ⟨β, rfl | rfl⟩
  · rw [algq_even, levq_of_lt J C (by omega)]
    simp
  · exact algq_odd J C ⟨β, rfl⟩

private theorem algN_rec (k : ℕ) :
    algN J C k = algq J C (k + 2) • ofR C -
      Complex.I • (algN J C (k + 1) * (ofR J)ᵀ - ofR J * algN J C (k + 1)) -
      ofR J * algN J C (k + 2) * (ofR J)ᵀ := by
  rcases Nat.even_or_odd' k with ⟨β, rfl | rfl⟩
  · rw [algN_even, algN_odd, show 2 * β + 2 = 2 * (β + 1) by ring, algN_even, algq_even]
    rcases Nat.lt_or_ge β n with h | h
    · rw [levP_rec J C h]
      simp only [map_sub, map_add, map_mul, ofR_smul, ofR_transpose, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    · rw [levP_of_le J C h, levP'_of_le J C h, levP_of_le J C (by omega),
        levq_of_lt J C (by omega)]
      simp
  · rw [algN_odd, show 2 * β + 1 + 1 = 2 * (β + 1) by ring, algN_even,
      show 2 * β + 1 + 2 = 2 * (β + 1) + 1 by ring, algN_odd,
      algq_odd J C ⟨β + 1, by ring⟩]
    rcases Nat.lt_or_ge β n with h | h
    · rw [levP'_rec J C h]
      simp only [map_sub, map_mul, ofR_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
        zero_smul]
      abel
    · rw [levP'_of_le J C h, levP_of_le J C (by omega), levP'_of_le J C (by omega)]
      simp

private theorem algM_rec (k : ℕ) :
    algM J C k = algq J C (k + 2) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      Complex.I • (algM J C (k + 1) * (ofR J)ᵀ - ofR J * algM J C (k + 1)) -
      ofR J * algM J C (k + 2) * (ofR J)ᵀ := by
  rcases Nat.even_or_odd' k with ⟨β, rfl | rfl⟩
  · rw [algM_even, algM_odd, show 2 * β + 2 = 2 * (β + 1) by ring, algM_even, algq_even]
    rcases Nat.lt_or_ge β n with h | h
    · rw [levQ_rec J C h]
      simp only [map_sub, map_add, map_mul, map_one, ofR_smul, ofR_transpose, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    · rw [levQ_of_le J C h, levQ'_of_le J C h, levQ_of_le J C (by omega),
        levq_of_lt J C (by omega)]
      simp
  · rw [algM_odd, show 2 * β + 1 + 1 = 2 * (β + 1) by ring, algM_even,
      show 2 * β + 1 + 2 = 2 * (β + 1) + 1 by ring, algM_odd,
      algq_odd J C ⟨β + 1, by ring⟩]
    rcases Nat.lt_or_ge β n with h | h
    · rw [levQ'_rec J C h]
      simp only [map_sub, map_mul, ofR_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
        zero_smul]
      abel
    · rw [levQ'_of_le J C h, levQ_of_le J C (by omega), levQ'_of_le J C (by omega)]
      simp

/-- The trace relation of the recursion at even indices, over `ℝ`. -/
private theorem levq_trace (hC : C.IsSymm) (β : ℕ) :
    (2 * β + 2 : ℝ) * levq J C (β + 1) = (n : ℝ) * levq J C (β + 1) +
      Matrix.trace (levQ J C β) - Matrix.trace (J * levQ J C (β + 1) * Jᵀ) := by
  rcases lt_trichotomy (β + 1) n with h | h | h
  · have hq := levq_formula J C h (Nat.succ_ne_zero β)
    rw [Nat.add_sub_cancel] at hq
    have hQ := congrArg Matrix.trace (levQ_rec J C (by omega : β < n))
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] at hQ
    have hanti : ((levQ' J C β))ᵀ = -levQ' J C β := (hist_symm J C hC (n - β)).2.2.2
    have htr : Matrix.trace (levQ' J C β * Jᵀ) = -Matrix.trace (J * levQ' J C β) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hanti,
        Matrix.mul_neg, Matrix.trace_neg]
    have hcast : ((n - (β + 1) : ℕ) : ℝ) = (n : ℝ) - β - 1 := by
      rw [Nat.cast_sub h.le]; push_cast; ring
    have hne : ((n - (β + 1) : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - (β + 1) := by omega
      exact_mod_cast this.ne'
    have hq' : ((n - (β + 1) : ℕ) : ℝ) * levq J C (β + 1) =
        Matrix.trace (J * levQ' J C β) + Matrix.trace (J * levQ J C (β + 1) * Jᵀ) := by
      rw [hq, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hcast] at hq'
    rw [hQ, htr]
    linear_combination (-2) * hq'
  · have hn : 0 < n := by omega
    have hβ : β = n - 1 := by omega
    subst hβ
    have hQ := levQ_rec J C (by omega : n - 1 < n)
    rw [Nat.sub_add_cancel hn, levQ'_pred J C hn, levQ_of_le J C le_rfl, levq_top] at hQ
    rw [Nat.sub_add_cancel hn, levq_top, hQ, levQ_of_le J C le_rfl]
    simp only [mul_one, one_smul, zero_mul, add_zero, mul_zero, sub_zero, Matrix.trace_one,
      Fintype.card_fin, Matrix.trace_zero]
    rw [Nat.cast_sub hn]
    push_cast
    ring
  · rw [levq_of_lt J C h, levQ_of_le J C (by omega), levQ_of_le J C (by omega)]
    simp

private theorem algM_trace (hC : C.IsSymm) (k : ℕ) (hk : Even k) :
    ((k : ℂ) + 2) * algq J C (k + 2) = (n : ℂ) * algq J C (k + 2) +
      Matrix.trace (algM J C k) - Matrix.trace (ofR J * algM J C (k + 2) * (ofR J)ᵀ) := by
  obtain ⟨β, rfl⟩ : ∃ β, k = 2 * β := ⟨k / 2, by obtain ⟨r, hr⟩ := hk; omega⟩
  rw [show 2 * β + 2 = 2 * (β + 1) by ring, algq_even, algM_even, algM_even,
    ← ofR_transpose, ← map_mul, ← map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace, Complex.ofRealHom_eq_coe,
    Complex.ofRealHom_eq_coe]
  have := levq_trace J C hC β
  push_cast
  exact_mod_cast this

private theorem algM_trace0 :
    (n : ℂ) * algq J C 0 = Matrix.trace (ofR J * algM J C 0 * (ofR J)ᵀ) := by
  rw [show (0 : ℕ) = 2 * 0 from rfl, algq_even, algM_even, ← ofR_transpose, ← map_mul,
    ← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, Complex.ofRealHom_eq_coe]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [Matrix.trace]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [levq, ite_true, hn.ne', ite_false]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn'), one_mul]

/-- The recursion computes the coefficients of `Q` and `N`. -/
private theorem true_eq_alg (hC : C.IsSymm) :
    (∀ k, (polyQ (ofR J)).coeff k = algq J C k) ∧
      ∀ k, cf (matN (ofR J) (ofR C)) k = algN J C k := by
  obtain ⟨-, hq⟩ := unique_q (ofR J) (cf (matN (ofR J) 1)) (algM J C)
    (fun k => (polyQ (ofR J)).coeff k) (algq J C)
    (fun k hk => cf_matN_of_le _ _ hk) (fun k hk => algM_of_le J C hk)
    (polyQ_coeff_top _) (algq_top J C)
    (fun k hk => polyQ_coeff_of_lt _ hk) (fun k hk => algq_of_lt J C hk)
    (fun k hk => polyQ_coeff_odd _ hk) (fun k hk => algq_odd J C hk)
    (fun k => cf_matN_rec _ _ k) (fun k => algM_rec J C k)
    (fun k _ => trace_rec_true _ k) (fun k hk => algM_trace J C hC k hk)
    (trace_rec_true_zero _) (algM_trace0 J C)
  have hq' : ∀ k, (polyQ (ofR J)).coeff k = algq J C k := fun k => congrFun hq k
  refine ⟨hq', fun k => ?_⟩
  have := unique_N (ofR J) (ofR C) (cf (matN (ofR J) (ofR C))) (algN J C) (algq J C)
    (fun k hk => cf_matN_of_le _ _ hk) (fun k hk => algN_of_le J C hk)
    (fun k => by rw [cf_matN_rec, hq']) (fun k => algN_rec J C k)
  exact congrFun this k

/-! ### Evaluation at a real frequency -/

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ β ∈ Finset.range m, (f (2 * β) + f (2 * β + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    abel

private theorem eval_matA (ω : ℝ) :
    (Polynomial.evalRingHom (ω : ℂ)).mapMatrix (matA (ofR J)) =
      (Complex.I * ↑ω) • 1 + J.map Complex.ofReal := by
  ext i j
  by_cases h : i = j <;> simp [matA, h]

private theorem eval_matB (ω : ℝ) :
    (Polynomial.evalRingHom (ω : ℂ)).mapMatrix (matB (ofR J)) =
      (-(Complex.I * ↑ω)) • 1 + J.map Complex.ofReal := by
  ext i j
  by_cases h : i = j <;> simp [matB, h]

private theorem psdMatrix_eq (ω : ℝ) :
    psdMatrix J C ω = ((polyQ (ofR J)).eval (ω : ℂ))⁻¹ •
      (Polynomial.evalRingHom (ω : ℂ)).mapMatrix (matN (ofR J) (ofR C)) := by
  have hC : (Polynomial.evalRingHom (ω : ℂ)).mapMatrix ((ofR C).map Polynomial.C) =
      C.map Complex.ofReal := by
    ext i j; simp
  have hT : ∀ M : Matrix (Fin n) (Fin n) ℂ[X],
      (Polynomial.evalRingHom (ω : ℂ)).mapMatrix Mᵀ =
        ((Polynomial.evalRingHom (ω : ℂ)).mapMatrix M)ᵀ := fun M => by ext i j; simp
  simp only [psdMatrix]
  rw [← eval_matA J ω, ← eval_matB J ω, Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv,
    Ring.inverse_eq_inv, ← RingHom.map_det, ← RingHom.map_det, ← RingHom.map_adjugate,
    ← RingHom.map_adjugate, matN, polyQ, map_mul, map_mul, hC, hT]
  simp only [Polynomial.eval_mul, Polynomial.coe_evalRingHom, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv]
  rw [mul_comm (Polynomial.eval (ω : ℂ) (matB (ofR J)).det)⁻¹]

private theorem eval_polyQ (hC : C.IsSymm) (ω : ℝ) :
    (polyQ (ofR J)).eval (ω : ℂ) = (psdDenominator J C ω : ℂ) := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * (n + 1)) (by rw [polyQ_natDegree]; omega),
    sum_range_two_mul (M := ℂ)]
  simp only [(true_eq_alg J C hC).1, algq_even, algq_odd J C ⟨_, rfl⟩, zero_mul, add_zero,
    psdDenominator, Complex.ofReal_sum]
  push_cast
  exact Finset.sum_congr rfl fun β _ => by ring

private theorem eval_matN (hC : C.IsSymm) (ω : ℝ) :
    (Polynomial.evalRingHom (ω : ℂ)).mapMatrix (matN (ofR J) (ofR C)) = psdNumerator J C ω := by
  ext i j
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact Fin.elim0 i
  have hdeg : (matN (ofR J) (ofR C) i j).natDegree < 2 * n := by
    have : (matN (ofR J) (ofR C) i j).natDegree ≤ 2 * n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have := congrFun (congrFun (cf_matN_of_le (ofR J) (ofR C) (k := N) (by omega)) i) j
      simpa [cf] using this
    omega
  have hc : ∀ k, (matN (ofR J) (ofR C) i j).coeff k = algN J C k i j := fun k => by
    have := congrFun (congrFun ((true_eq_alg J C hC).2 k) i) j
    simpa [cf] using this
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_eq_sum_range' hdeg, sum_range_two_mul (M := ℂ)]
  simp only [hc]
  simp only [algN_even, algN_odd]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hP : levP' J C m = 0 := by simpa using levP'_pred J C hn
  rw [Finset.sum_add_distrib, Finset.sum_range_succ
    (fun β => (Complex.I • ofR (levP' J C β)) i j * (ω : ℂ) ^ (2 * β + 1)), hP]
  simp only [psdNumerator, Nat.add_sub_cancel, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.sum_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Complex.ofRealHom_eq_coe, map_zero, Matrix.zero_apply]
  simp only [Complex.ofReal_sum, mul_zero, zero_mul, add_zero]
  push_cast
  rw [Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun β _ => by ring

/-! ### The denominator as a product over the eigenvalues -/

private theorem card_roots_charpoly :
    Multiset.card (J.map Complex.ofReal).charpoly.roots = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private theorem charpoly_eval_prod (t : ℂ) :
    (J.map Complex.ofReal).charpoly.eval t =
      ((J.map Complex.ofReal).charpoly.roots.map fun μ => t - μ).prod := by
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (Matrix.charpoly_monic _) IsAlgClosed.card_roots_eq_natDegree]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro μ _
  simp

private theorem det_smul_one_add (c : ℂ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ) + J.map Complex.ofReal).det =
      ((J.map Complex.ofReal).charpoly.roots.map fun μ => μ + c).prod := by
  have h1 := Matrix.eval_charpoly (J.map Complex.ofReal) (-c)
  have h2 : Matrix.scalar (Fin n) (-c) - J.map Complex.ofReal =
      -(c • (1 : Matrix (Fin n) (Fin n) ℂ) + J.map Complex.ofReal) := by
    ext i j
    by_cases h : i = j <;> simp [h]
    ring
  rw [h2, Matrix.det_neg, Fintype.card_fin, charpoly_eval_prod] at h1
  have h3 := Multiset.prod_map_neg ((J.map Complex.ofReal).charpoly.roots.map fun μ => -c - μ)
  rw [Multiset.map_map, Multiset.card_map, card_roots_charpoly J] at h3
  have h4 : ((J.map Complex.ofReal).charpoly.roots.map fun μ => μ + c) =
      (J.map Complex.ofReal).charpoly.roots.map (Neg.neg ∘ fun μ => -c - μ) := by
    apply Multiset.map_congr rfl
    intro μ _
    simp
  rw [h4, h3, h1, ← mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by ring, one_pow, one_mul]

private theorem eval_polyQ_prod (ω : ℝ) :
    (polyQ (ofR J)).eval (ω : ℂ) =
      ((J.map Complex.ofReal).charpoly.roots.map fun μ => μ ^ 2 + (ω : ℂ) ^ 2).prod := by
  rw [polyQ, Polynomial.eval_mul, ← Polynomial.coe_evalRingHom, RingHom.map_det,
    RingHom.map_det, eval_matA, eval_matB, det_smul_one_add, det_smul_one_add,
    ← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro μ _
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem prod_roots_ne_zero (hJ : ∀ μ ∈ (J.map Complex.ofReal).charpoly.roots, 0 < μ.re)
    (ω : ℝ) :
    ((J.map Complex.ofReal).charpoly.roots.map fun μ => μ ^ 2 + (ω : ℂ) ^ 2).prod ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h0
  obtain ⟨μ, hμ, h⟩ := Multiset.mem_map.mp h0
  have hre := hJ μ hμ
  have hf : (μ + Complex.I * ω) * (μ - Complex.I * ω) = 0 := by
    rw [← h]
    ring_nf
    rw [Complex.I_sq]
    ring
  rcases mul_eq_zero.mp hf with h1 | h1
  · have := congrArg Complex.re h1
    simp at this
    linarith
  · have := congrArg Complex.re h1
    simp at this
    linarith

/-! ### The auto-spectra -/

private theorem levP'_diag (hC : C.IsSymm) (α : ℕ) (j : Fin n) : levP' J C α j j = 0 := by
  have h := congrFun (congrFun (hist_symm J C hC (n - α)).2.1 j) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  change levP' J C α j j = -levP' J C α j j at h
  linarith

private theorem psdNumerator_diag (hC : C.IsSymm) (ω : ℝ) (j : Fin n) :
    psdNumerator J C ω j j =
      ((∑ α ∈ Finset.range n, ω ^ (2 * α) * levP J C α j j : ℝ) : ℂ) := by
  simp only [psdNumerator, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.sum_apply, smul_eq_mul, levP'_diag J C hC, mul_zero, Finset.sum_const_zero,
    Complex.ofReal_zero, add_zero]

private theorem psdDenominator_neg (ω : ℝ) : psdDenominator J C (-ω) = psdDenominator J C ω := by
  simp only [psdDenominator, pow_mul, neg_sq]

end Proof

/-- **Leverrier–Faddeev recursion for the noise power spectral density.**
Near a stable fixed point, the stationary power spectral density matrix
`S(ω) = (iωI + J)⁻¹ C (−iωI + J)⁻ᵀ` of the linear time-invariant system
`ẋ = −Jx + Lη` with input covariance `C` is the rational function
`S(ω) = N(ω)/Q(ω)` with numerator
`N(ω) = ∑_{α<n} P_α ω^{2α} + iω ∑_{α<n-1} P'_α ω^{2α}` and denominator
`Q(ω) = ∑_{α≤n} q_α ω^{2α}`, computed without any matrix inversion. From
`Pₙ = P'ₙ = 0`, the numerator recursion is
`P'_{α-1} = JP_α − P_αJᵀ − JP'_αJᵀ` and
`P_{α-1} = q_αC + P'_{α-1}Jᵀ − JP'_{α-1} − JP_αJᵀ`; with `qₙ = 1`, the
denominator recursion is
`q_α = (n−α)⁻¹[Tr(JQ'_{α-1}) + Tr(JQ_αJᵀ)]` for `α < n`, where `Q, Q'`
obey the numerator recursion with `C` replaced by `1`. Each `P_α` is
symmetric and each `P'_α` antisymmetric, so the auto-spectra (diagonal
entries) are real even functions of `ω`; the denominator factors as
`Q(ω) = ∏_j (λ_j² + ω²)` over the eigenvalues `λ_j` of `J`.

The symmetry hypothesis on `C` and the positive-real-part hypothesis on the
eigenvalues of `J` are the source's standing assumptions (an input
covariance matrix; a stable fixed point with a stationary state).

Source: Shivang Rawat and Stefano Martiniani, "Element-wise and recursive
solutions for the power spectral density of biological stochastic dynamical
systems at fixed points", Physical Review Research 6 (2024), 043179,
https://doi.org/10.1103/physrevresearch.6.043179. Preprint version:
arXiv:2305.19890 (2023), recursive solution theorem (Leverrier–Faddeev-type
algorithm), trace lemma and the discrete-time series theorem,
https://doi.org/10.48550/arXiv.2305.19890. -/
theorem psd_leverrier_faddeev_recursion {n : ℕ}
    (J C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsSymm)
    (hJ : ∀ μ ∈ (J.map Complex.ofReal).charpoly.roots, 0 < μ.re) :
    levP J C n = 0 ∧
    levP' J C n = 0 ∧
    levQ J C n = 0 ∧
    levQ' J C n = 0 ∧
    (∀ β, β < n →
      levP' J C β = J * levP J C (β + 1) - levP J C (β + 1) * Jᵀ -
        J * levP' J C (β + 1) * Jᵀ ∧
      levP J C β = levq J C (β + 1) • C + levP' J C β * Jᵀ -
        J * levP' J C β - J * levP J C (β + 1) * Jᵀ) ∧
    (∀ β, β < n →
      levQ' J C β = J * levQ J C (β + 1) - levQ J C (β + 1) * Jᵀ -
        J * levQ' J C (β + 1) * Jᵀ ∧
      levQ J C β = levq J C (β + 1) • 1 + levQ' J C β * Jᵀ -
        J * levQ' J C β - J * levQ J C (β + 1) * Jᵀ) ∧
    levq J C n = 1 ∧
    (∀ α, α < n → α ≠ 0 →
      levq J C α = (↑(n - α) : ℝ)⁻¹ *
        (Matrix.trace (J * levQ' J C (α - 1)) +
          Matrix.trace (J * levQ J C α * Jᵀ))) ∧
    (n ≠ 0 → levq J C 0 = (↑n : ℝ)⁻¹ * Matrix.trace (J * levQ J C 0 * Jᵀ)) ∧
    (∀ α, (levP J C α).IsSymm ∧ (levP' J C α)ᵀ = -(levP' J C α)) ∧
    ∀ ω : ℝ,
      (psdDenominator J C ω : ℂ) ≠ 0 ∧
      psdMatrix J C ω = (psdDenominator J C ω : ℂ)⁻¹ • psdNumerator J C ω ∧
      (psdDenominator J C ω : ℂ) =
        Multiset.prod ((J.map Complex.ofReal).charpoly.roots.map
          (fun μ => μ ^ 2 + (ω : ℂ) ^ 2)) ∧
      ∀ j : Fin n, (psdMatrix J C ω j j).im = 0 ∧
        psdMatrix J C (-ω) j j = psdMatrix J C ω j j := by
  have hmain : ∀ ω : ℝ,
      psdMatrix J C ω = (psdDenominator J C ω : ℂ)⁻¹ • psdNumerator J C ω := fun ω => by
    rw [psdMatrix_eq, eval_polyQ J C hC, eval_matN J C hC]
  have hprod : ∀ ω : ℝ, (psdDenominator J C ω : ℂ) =
      Multiset.prod ((J.map Complex.ofReal).charpoly.roots.map
        (fun μ => μ ^ 2 + (ω : ℂ) ^ 2)) := fun ω => by
    rw [← eval_polyQ J C hC, eval_polyQ_prod]
  refine ⟨levP_of_le J C le_rfl, levP'_of_le J C le_rfl, levQ_of_le J C le_rfl,
    levQ'_of_le J C le_rfl, fun β hβ => ⟨levP'_rec J C hβ, levP_rec J C hβ⟩,
    fun β hβ => ⟨levQ'_rec J C hβ, levQ_rec J C hβ⟩, levq_top J C,
    fun α hα h0 => levq_formula J C hα h0, fun hn => by simp [levq, hn],
    fun α => ⟨(hist_symm J C hC (n - α)).1, (hist_symm J C hC (n - α)).2.1⟩,
    fun ω => ⟨?_, hmain ω, hprod ω, fun j => ⟨?_, ?_⟩⟩⟩
  · rw [hprod]
    exact prod_roots_ne_zero J hJ ω
  · rw [hmain, Matrix.smul_apply, psdNumerator_diag J C hC, smul_eq_mul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [hmain, hmain, Matrix.smul_apply, Matrix.smul_apply, psdNumerator_diag J C hC,
      psdNumerator_diag J C hC, psdDenominator_neg]
    simp only [pow_mul, neg_sq]

end WantedExt.Biology.NoisePowerSpectralDensityWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Function.Basic

/-!
# Leverrier–Faddeev recursion for the noise power spectral density

The stationary power spectral density of a linear time-invariant stochastic
system at a stable fixed point, as a rational matrix function with
inverse-free recursive coefficients.
-/

@[expose] public section

namespace WantedExt.Biology.NoisePowerSpectralDensityWanted

open scoped BigOperators Matrix

/-- Joint state of the descending Leverrier–Faddeev recursion at one level:
the numerator matrices `P`, `P'` (for the input covariance `C`), the
denominator matrices `Q`, `Q'` (the same recursion with `C` replaced by `1`),
and the denominator coefficients accumulated so far. -/
structure RecState (n : ℕ) where
  P : Matrix (Fin n) (Fin n) ℝ
  P' : Matrix (Fin n) (Fin n) ℝ
  Q : Matrix (Fin n) (Fin n) ℝ
  Q' : Matrix (Fin n) (Fin n) ℝ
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
theorem_wanted psd_leverrier_faddeev_recursion {n : ℕ}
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
        psdMatrix J C (-ω) j j = psdMatrix J C ω j j

end WantedExt.Biology.NoisePowerSpectralDensityWanted

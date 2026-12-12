/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import MathlibExt.Analysis.Matrix.AugmentedSystem

/-!
# Rejecting a normalized input–output differential invariant

After eliminating hidden states, the accessible signals (both inputs and outputs) and their
ordinary time derivatives enter through polynomials. The coefficients on the left may depend
on an unknown parameter, but they are constant across sampling times. The statistic uses neither
the coefficients nor a parameter estimate. Its error budget is deterministic; it does not
assert that errors in different polynomial evaluations are statistically independent.
-/

@[expose] public section

namespace DifferentialInvariant

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

/-- For real signals indexed by `ι`, the jet at time `t` assigns to `(i,k)` the `k`-th iterated
time derivative of signal `i` at `t`, including the signal itself for `k = 0`. Derivatives use
Mathlib's totalized derivative; for classical jets the derivatives used must exist.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential
Algebra*, arXiv:1603.09730, §2.4 (derivative coordinates of the input–output equations). -/
noncomputable def signalJet {ι : Type*} (signal : ι → ℝ → ℝ) (t : ℝ) (ik : ι × ℕ) : ℝ :=
  iteratedDeriv ik.2 (signal ik.1) t

/-- Given `m` recorded jets and `n` differential polynomials in the real signal and derivative
coordinates, the `j,i` entry of the design matrix is polynomial `i` evaluated at jet `j`.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential
Algebra*, arXiv:1603.09730, §2.4 (construction of `A`). -/
noncomputable def design {ι : Type*} {m n : ℕ} (ψ : Fin n → MvPolynomial (ι × ℕ) ℝ)
    (jets : Fin m → ι × ℕ → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i => MvPolynomial.eval (jets j) (ψ i)

/-- Given `m` jets and a real differential polynomial `ξ`, the response column has `j`-th entry
`ξ` evaluated at jet `j`. Moving it to the right fixes its coefficient to one.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential
Algebra*, arXiv:1603.09730, §2.4 (construction of `b`). -/
noncomputable def response {ι : Type*} {m : ℕ} (ξ : MvPolynomial (ι × ℕ) ℝ)
    (jets : Fin m → ι × ℕ → ℝ) : EuclideanSpace ℝ (Fin m) :=
  toLp 2 fun j => MvPolynomial.eval (jets j) ξ

/-- Let `ψ₁,…,ψₙ,ξ` be real differential polynomials in the jets of the input and output signals,
`cᵢ(p)` any coefficient functions on the admissible parameter set, and `tⱼ` any `m` sample
times. Form `A,b` by evaluating the polynomials on the exact jets, and `A',b'` on the observed
jets. If the sum of the spectral error of `A'` and the Euclidean error of `b'` is strictly less
than the `(n+1)`-st singular value of `[A',b']`, no parameter satisfies the normalized invariant
at all sample times. This implication holds for every `m,n`; it can reject only for `m > n`.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential
Algebra*, arXiv:1603.09730, §§2.4, 3.2, Theorem 3.2 and Remark 3.5. -/
theorem no_parameter_of_augmented_error_lt {ι P : Type*} {m n : ℕ}
    (ψ : Fin n → MvPolynomial (ι × ℕ) ℝ) (ξ : MvPolynomial (ι × ℕ) ℝ)
    (c : P → Fin n → ℝ) (signal : ι → ℝ → ℝ) (time : Fin m → ℝ)
    (observed : Fin m → ι × ℕ → ℝ) :
    let exactJets := fun j => signalJet signal (time j)
    let A := design ψ exactJets
    let b := response ξ exactJets
    let A' := design ψ observed
    let b' := response ξ observed
    ‖A' - A‖ + ‖b' - b‖ <
        (fromCols A' (replicateCol Unit b')).toEuclideanLin.singularValues n →
      ¬ ∃ p : P, ∀ j : Fin m,
        ∑ i, c p i * MvPolynomial.eval (exactJets j) (ψ i) = MvPolynomial.eval (exactJets j) ξ := by
  intro exactJets A b A' b' hreject ⟨p, hp⟩
  have hsol : b ∈ LinearMap.range A.toEuclideanLin := by
    refine ⟨toLp 2 (c p), ?_⟩
    ext j
    change (∑ i, MvPolynomial.eval (exactJets j) (ψ i) * c p i) = MvPolynomial.eval (exactJets j) ξ
    simpa only [mul_comm] using hp j
  obtain ⟨h₁, h₂⟩ := singularValues_augmented_le_of_mem_range A A' b b' hsol
  exact (not_lt_of_ge (by simpa only [Fintype.card_fin] using h₁.trans h₂)) hreject

end DifferentialInvariant

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Mul
import Domains.Biology.Dynamics.LooplessFluxNotContainsLoopIffCertificates
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Sign-pattern alternative for loopless flux

For a real matrix `A` and a ternary pattern `d ∈ {-1, 0, 1}ⁿ`, either some nonzero kernel
vector of `A` has signs in `{dᵢ, 0}` at every coordinate, or some `y` has
`sign ((Aᵀ y)ᵢ) = dᵢ` at every coordinate with `dᵢ ≠ 0`, but not both. The main result is
`signPattern_alternative`, proved by instantiating
`WantedExt.Biology.LooplessFluxWanted.not_containsLoop_iff_certificates` at the pattern
itself (a ternary pattern equals its own signs), negating the certificate, and spanning the
kernel of `A` by a basis indexed by `Fin (Module.finrank ℝ _)`
(the private helper `exists_ker_spanning` in this file).

Source: E. Noor, N. E. Lewis, R. Milo, "A proof for loop-law constraints in stoichiometric
metabolic networks", BMC Systems Biology 6 (2012), 140, Corollary 1 (from Gordan's theorem),
https://doi.org/10.1186/1752-0509-6-140.

## Main results

* `signPattern_alternative`: the sign-pattern alternative stated above.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.LooplessFlux
open WantedExt.Biology.LooplessFluxWanted

open Matrix

/-- Every real matrix admits a matrix whose rows span the kernel of its linear map: a basis
of the kernel indexed by `Fin (Module.finrank ℝ _)`, coerced to ambient vectors. -/
private theorem exists_ker_spanning {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (k : ℕ) (N : Matrix (Fin k) (Fin n) ℝ),
      Submodule.span ℝ (Set.range N) = LinearMap.ker A.mulVecLin := by
  refine ⟨Module.finrank ℝ (LinearMap.ker A.mulVecLin),
    (LinearMap.ker A.mulVecLin).subtype ∘
      Module.finBasis ℝ (LinearMap.ker A.mulVecLin), ?_⟩
  rw [Set.range_comp, Submodule.span_image,
    (Module.finBasis ℝ (LinearMap.ker A.mulVecLin)).span_eq,
    Submodule.map_subtype_top]

/-- **Sign-pattern alternative.** For every real matrix `A` and every ternary pattern
`d ∈ {-1, 0, 1}ⁿ`, there is `x ≠ 0` with `A x = 0` and `sign xᵢ ∈ {dᵢ, 0}` for every `i` if and
only if there is no `y` with `sign ((Aᵀ y)ᵢ) = dᵢ` for every `i` with `dᵢ ≠ 0`.

Source: E. Noor, N. E. Lewis, R. Milo, "A proof for loop-law constraints in stoichiometric
metabolic networks", BMC Systems Biology 6 (2012), 140, Corollary 1 (from Gordan's theorem),
https://doi.org/10.1186/1752-0509-6-140. -/
public theorem signPattern_alternative {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ d : Fin n → ℝ, (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) →
      ((∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧
        ∀ i, Real.sign (x i) = d i ∨ Real.sign (x i) = 0) ↔
      ¬ ∃ y : Fin m → ℝ, ∀ i, d i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = d i) := by
  intro d hd
  have hsign : ∀ i, Real.sign (d i) = d i := by
    intro i
    rcases hd i with h | h | h
    · rw [h, Real.sign_neg, Real.sign_one]
    · rw [h, Real.sign_zero]
    · rw [h, Real.sign_one]
  have hloop : ContainsLoop A d ↔
      (∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧
        ∀ i, Real.sign (x i) = d i ∨ Real.sign (x i) = 0) := by
    simp only [ContainsLoop, hsign]
  obtain ⟨k, N, hN⟩ := exists_ker_spanning A
  have hcert := (not_containsLoop_iff_certificates A d N hN).1
  simp only [hsign] at hcert
  have hneg : (∃ y : Fin m → ℝ, ∀ i, d i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = -d i) ↔
      (∃ y : Fin m → ℝ, ∀ i, d i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = d i) := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨-y, fun i hi => ?_⟩
      have hmap : Aᵀ *ᵥ (-y) = -(Aᵀ *ᵥ y) := map_neg Aᵀ.mulVecLin y
      rw [hmap, Pi.neg_apply, Real.sign_neg, hy i hi, neg_neg]
    · rintro ⟨y, hy⟩
      refine ⟨-y, fun i hi => ?_⟩
      have hmap : Aᵀ *ᵥ (-y) = -(Aᵀ *ᵥ y) := map_neg Aᵀ.mulVecLin y
      rw [hmap, Pi.neg_apply, Real.sign_neg, hy i hi]
  rw [← hloop]
  constructor
  · intro hL hQ
    exact hcert.mpr (hneg.mpr hQ) hL
  · intro hnQ
    by_contra hC
    exact hnQ (hneg.mp (hcert.mp hC))

end Domains.Biology.Dynamics.LooplessFlux

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.CoefficientQuotientOperator
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The native tensor quotient chart intertwines the actual induced End action

The existing native tensor quotient equivalence identifies M tensor N/K
with the quotient of M tensor N by the actual coefficient inclusion image.
The actual End value on M commutes with this chart. Consequently native
End-ring conjugation identifies its tensor action with the induced quotient
End and transports every original power without a new End-ring factory.

The original tensor maps and original quotient representatives are retained.
No comparison-isomorphism premise, flatness or small-carrier assumption is used.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vN

namespace MathlibExt.TensorCoefficientQuotient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {N : Type vN} [AddCommGroup N] [Module R N]

/-- **The actual native quotient chart intertwines the original End action.**
For \(c_K:M\otimes_R(N/K)\cong(M\otimes_R N)/J_K\), one has
\(c_K e_{N/K}=\bar e_K c_K\).

**Context.** The chart is exactly native \(\operatorname{tensorQuotientEquiv}\).
Its pure tensor classes retain \(m\otimes[n]\mapsto[m\otimes n]\).

Source: derived here. -/
theorem tensorQuotientChart_operator_square (e : Module.End R M) (K : Submodule R N) :
    (TensorProduct.tensorQuotientEquiv M K).toLinearMap.comp (e.rTensor (N ⧸ K)) =
      (quotientEnd e K).comp (TensorProduct.tensorQuotientEquiv M K).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := K.mkQ_surjective q
  rfl

/-- **Native End-ring conjugation gives exactly the original quotient End.**
One has \(\operatorname{conj}_{c_K}(e_{N/K})=\bar e_K\).

**Context.** The conjugation is the native ring equivalence of the
actual tensor quotient chart; the preceding original intertwining equation proves its value.

Source: derived here. -/
theorem native_conjugate_tensorEnd_eq_quotientEnd (e : Module.End R M) (K : Submodule R N) :
    (TensorProduct.tensorQuotientEquiv M K).conjRingEquiv (e.rTensor (N ⧸ K)) =
      quotientEnd e K := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (TensorProduct.tensorQuotientEquiv M K).surjective q
  change (TensorProduct.tensorQuotientEquiv M K)
    (e.rTensor (N ⧸ K) ((TensorProduct.tensorQuotientEquiv M K).symm
      ((TensorProduct.tensorQuotientEquiv M K) x))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (tensorQuotientChart_operator_square e K) x

/-- **The original chart intertwines every native End power.**
For every \(k\in\mathbb N\), one has \(c_K e_{N/K}^{k}=\bar e_K^{k}c_K\).

**Context.** This is the power law of the existing native conjugation
ring equivalence, with the actual quotient End value proved above.

Source: derived here. -/
theorem tensorQuotientChart_power_square (e : Module.End R M) (K : Submodule R N) (k : ℕ) :
    (TensorProduct.tensorQuotientEquiv M K).toLinearMap.comp ((e.rTensor (N ⧸ K)) ^ k) =
      ((quotientEnd e K) ^ k).comp (TensorProduct.tensorQuotientEquiv M K).toLinearMap := by
  have hp := (TensorProduct.tensorQuotientEquiv M K).conjRingEquiv.map_pow
    (e.rTensor (N ⧸ K)) k
  rw [native_conjugate_tensorEnd_eq_quotientEnd] at hp
  apply LinearMap.ext
  intro x
  have h := congrArg (fun f : Module.End R ((M ⊗[R] N) ⧸ coefficientRange M K) =>
    f ((TensorProduct.tensorQuotientEquiv M K) x)) hp
  change (TensorProduct.tensorQuotientEquiv M K)
    (((e.rTensor (N ⧸ K)) ^ k) ((TensorProduct.tensorQuotientEquiv M K).symm
      ((TensorProduct.tensorQuotientEquiv M K) x))) = _ at h
  simpa only [LinearEquiv.symm_apply_apply] using h

/-- **The actual tensor coefficient quotient retains native End powers.**
For every \(k\), one has \(\overline{e^{k}}_K=\bar e_K^{k}\).

**Context.** Native tensor power preservation and native mapQ power
preservation apply to the proved invariant original coefficient range, with no outcome premise.

Source: derived here. -/
theorem quotientEnd_pow (e : Module.End R M) (K : Submodule R N) (k : ℕ) :
    quotientEnd (e ^ k) K = (quotientEnd e K) ^ k := by
  simpa only [quotientEnd, LinearMap.rTensor_pow] using
    (Submodule.mapQ_pow (p := coefficientRange M K) (f := e.rTensor N)
      (tensorEnd_preserves_coefficientRange e K) k)

/-- **The actual quotient projection retains the original power action.**
For every \(k\), one has \(\bar e_K^{k}\pi_K=\pi_K(e^{k})_N\).

**Context.** This is the original native projection square for the
actual power End value, using the proved identification of its induced quotient power.

Source: derived here. -/
theorem quotientEnd_power_projection_square (e : Module.End R M) (K : Submodule R N) (k : ℕ) :
    ((quotientEnd e K) ^ k).comp (coefficientRange M K).mkQ =
      (coefficientRange M K).mkQ.comp ((e ^ k).rTensor N) := by
  rw [← quotientEnd_pow] <;> exact quotientEnd_projection_square (e ^ k) K

end MathlibExt.TensorCoefficientQuotient

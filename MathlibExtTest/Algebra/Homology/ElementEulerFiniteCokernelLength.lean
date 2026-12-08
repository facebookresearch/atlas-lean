/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.Algebra.Homology.ElementEulerFiniteCokernelLength

@[expose] public section
set_option autoImplicit false
noncomputable section
universe u v

/-- The comparison applies to the standard scalar reduction modules, which
are the special fibers used by a finite local order and its normalization. -/
example {R : Type u} [CommRing R] {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (r : R) (i : M₁ →ₗ[R] M₂) (p : M₂ →ₗ[R] M₃)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : Function.Exact i p)
    (hr₁ : Function.Injective (LinearMap.lsmul R M₁ r))
    (hr₂ : Function.Injective (LinearMap.lsmul R M₂ r))
    (hquot : Module.length R (M₁ ⧸ (LinearMap.lsmul R M₁ r).range) ≠ ⊤)
    (hM₃ : Module.length R M₃ ≠ ⊤) :
    Module.length R (QuotSMulTop r M₁) = Module.length R (QuotSMulTop r M₂) := by
  rw [← (Module.elementCokernelEquivQuotSMulTop R M₁ r).length_eq,
    ← (Module.elementCokernelEquivQuotSMulTop R M₂ r).length_eq]
  exact Module.length_lsmul_cokernel_eq_of_shortExact R r i p hi hp hip hr₁ hr₂ hquot hM₃

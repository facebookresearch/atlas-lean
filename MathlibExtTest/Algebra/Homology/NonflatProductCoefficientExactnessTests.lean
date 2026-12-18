/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeProductCoefficientRetractExactness
public import MathlibExtTest.Algebra.Homology.SourceReindexNonflatCoefficientBoundaryTests
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# A genuine original short exact sequence fails under nonflat coefficients

Take the original cokernel row ℤ--×2→ℤ→coker(×2), whose first map is
injective and which is genuinely short exact. The coefficient E=extendScalars
(ℤ→ZMod2) maps ×2 to a map killing the original nonzero tensor1⊗1.
Thus the E-image fails first monicity. This actual first-map defect obstructs unrestricted coefficient short-exact
transport. No product factory, expected nonflat outcome or abstract replacement
row is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.NonflatProductCoefficientExactness

open MathlibExtTest.SourceReindexNonflatCoefficientBoundary

/-- **The original integral coefficient arrow is the actual multiplication-by-two map.**
For ModuleCat ℤ, v=ofHom u with u(x)=2x. Its original integral injectivity
was proved by arithmetic and the same v is used in the native cokernel
short complex; no coefficient model or expected kernel outcome is introduced.

Source: derived here.
-/
abbrev v : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom u

/-- **The original integral arrow has its native cokernel short exact sequence.**
Use S=cokernelSequence(v) on the original ModuleCat ℤ objects. Native
original injectivity makes v mono, so exactness of the cokernel sequence and
its quotient epimorphism earn genuine ShortExact. No tensor exactness is assumed.

Source: derived here.
-/
abbrev S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk v (cokernel.π v) (cokernel.condition v)

/-- **The original integral cokernel row is genuinely short exact.**
For v=×2, native exact_cokernel and actual integral injectivity give S.ShortExact.
Its last arrow remains the original canonical cokernel projection. The original
row exactness is independent of the nonflat coefficient extension, not an
expected mapped-sequence result.

Source: derived here.
-/
theorem hS : S.ShortExact := by
  letI : Mono v := (ModuleCat.mono_iff_injective v).mpr u_injective
  exact ⟨ShortComplex.exact_cokernel v, inferInstance, inferInstance⟩

/-- **The actual nonflat coefficient image fails first monicity on this original row.**
For E=extendScalars χ, S.f=v and E(v) kills nonzero original z=1⊗1.
The actual injectivity failure proves ¬Mono(E(S.f)) by the native ModuleCat
characterization. No expected mapped kernel or general coefficient comparison
isomorphism is supplied as a hypothesis.

Source: derived here.
-/
theorem mapped_first_not_mono :
    ¬ Mono ((ModuleCat.extendScalars χ).map S.f) := by
  intro hm
  have hi := (ModuleCat.mono_iff_injective ((ModuleCat.extendScalars χ).map S.f)).mp hm
  exact extend_u_not_injective hi

/-- **The actual nonflat coefficient image is not short exact.**
For the original genuine SES S, native ShortExact of E(S) would require
its original first map E(v) mono, contradicting the actual nonzero tensor
witness. Thus the original mapped row fails short exactness without replacing
its cokernel or assuming an expected tensor-defect outcome.

Source: derived here.
-/
theorem mapped_not_shortExact : ¬ (S.map (ModuleCat.extendScalars χ)).ShortExact :=
  fun h => mapped_first_not_mono h.mono_f

/-- **The original SES and actual mapped failure retain the genuine nonflat witness.**
For S and E, original ShortExact holds while E(S) fails ShortExact.
The same original pure tensor z is nonzero and E(v)(z)=0. These earned
facts preserve the actual source and coefficient maps, with no generic
nonflatness or expected homology comparison premise.

Source: derived here.
-/
theorem genuine_original_SES_nonflat_failure :
    S.ShortExact ∧ ¬ (S.map (ModuleCat.extendScalars χ)).ShortExact ∧ z ≠ 0 ∧
      (ModuleCat.extendScalars χ).map v z = 0 :=
  ⟨hS, mapped_not_shortExact, z_ne_zero, extend_u_z_zero⟩

/-- **A native product with the actual nonflat coefficient as a component cannot preserve this SES.**
For a family F with F(j)=extendScalars χ, the native product coefficient
has that actual component as a natural retract. If its original S-image
were ShortExact, native row-retract descent would make the component image
ShortExact, contradicting the genuine ×2 tensor witness. No product factory
or expected nonflat result is assumed.

Source: derived here.
-/
theorem product_with_nonflat_component_not_shortExact
    {J : Type} [HasProductsOfShape J (ModuleCat.{0} (ZMod 2))]
    (F : J → ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2))
    [∀ j, (F j).Additive]
    [(Functor.pi' F ⋙ (Pi.functor J : (J → ModuleCat.{0} (ZMod 2)) ⥤
      ModuleCat.{0} (ZMod 2))).Additive]
    (j : J) (hj : F j = ModuleCat.extendScalars χ) :
    ¬ (S.map (Functor.pi' F ⋙
      (Pi.functor J : (J → ModuleCat.{0} (ZMod 2)) ⥤ ModuleCat.{0} (ZMod 2)))).ShortExact := by
  intro hP
  have h := map_shortExact_of_native_product_coefficient F S j hP
  rw [hj] at h
  exact mapped_not_shortExact h

end MathlibExtTest.NonflatProductCoefficientExactness

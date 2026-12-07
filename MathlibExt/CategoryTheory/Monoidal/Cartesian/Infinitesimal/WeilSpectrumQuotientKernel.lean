/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum

/-!
# The quotient locus in a relative spectrum presheaf

The points annihilating an ideal form a subpresheaf, stable under restriction by
postcomposition. The quotient spectrum presheaf is naturally isomorphic to this
subpresheaf through the range of the native spectrum map of the quotient homomorphism.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.WeilSpectrum

open MonoidalCategory Opposite
open scoped RingObj CommRingObj

universe u v uₖ w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R)) {A : Type w} [CommRing A] [Algebra k A]
  (I : Ideal A)

/-- The actual subpresheaf of points which send every element of `I` to zero. -/
@[implicit_reducible]
def quotientKernel : Subfunctor (presheaf scalars A) where
  obj T := {p | ∀ a ∈ I, (p : PointHom scalars A T.unop) a = 0}
  map {S T} f := by
    intro p hp a ha
    let := PolynomialLocus.scalarAlgebra R scalars S.unop
    let := PolynomialLocus.scalarAlgebra R scalars T.unop
    change ((PolynomialLocus.scalarRestriction R scalars f.unop).comp p) a = 0
    rw [AlgHom.comp_apply, hp a ha, map_zero]

/-- The native contravariant spectrum transformation of the quotient algebra map. -/
abbrev quotientPresheafMap : presheaf scalars (A ⧸ I) ⟶ presheaf scalars A :=
  (presheafFunctor scalars).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op

/-- The range of the actual quotient transformation is the ideal-annihilating subpresheaf. -/
theorem range_quotientPresheafMap :
    Subfunctor.range (quotientPresheafMap scalars I) = quotientKernel scalars I := by
  ext T p
  let := PolynomialLocus.scalarAlgebra R scalars T.unop
  change (∃ q : PointHom scalars (A ⧸ I) T.unop,
    q.comp (Ideal.Quotient.mkₐ k I) = p) ↔ ∀ a ∈ I, p a = 0
  constructor
  · rintro ⟨q, rfl⟩ a ha
    have hz : Ideal.Quotient.mkₐ k I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [AlgHom.comp_apply, hz, map_zero]
  · intro hp
    exact ⟨Ideal.Quotient.liftₐ I p hp, Ideal.Quotient.liftₐ_comp I p hp⟩

/-- The quotient transformation is monic: the original quotient homomorphism determines a
quotient point uniquely by precomposition. -/
theorem mono_quotientPresheafMap : Mono (quotientPresheafMap scalars I) := by
  rw [NatTrans.mono_iff_mono_app]
  intro T
  rw [mono_iff_injective]
  intro p q h
  let := PolynomialLocus.scalarAlgebra R scalars T.unop
  exact Ideal.Quotient.algHom_ext k h

/-- The quotient presheaf is isomorphic to the ideal-annihilating subpresheaf, by the native
isomorphism to the range of a mono and the identification of that range. -/
def quotientKernelIso : presheaf scalars (A ⧸ I) ≅ (quotientKernel scalars I).toFunctor := by
  letI := mono_quotientPresheafMap scalars I
  exact asIso (Subfunctor.toRange (quotientPresheafMap scalars I)) ≪≫
    eqToIso (congrArg Subfunctor.toFunctor (range_quotientPresheafMap scalars I))

/-- Following the comparison by the subpresheaf inclusion gives the actual quotient spectrum
map. -/
@[reassoc]
theorem quotientKernelIso_hom_ι :
    (quotientKernelIso scalars I).hom ≫ (quotientKernel scalars I).ι =
      quotientPresheafMap scalars I := by
  unfold quotientKernelIso
  rw [Iso.trans_hom, Category.assoc]
  have h (G H : Subfunctor (presheaf scalars A)) (e : G = H) :
      eqToHom (congrArg Subfunctor.toFunctor e) ≫ H.ι = G.ι := by
    subst H
    exact Category.id_comp _
  rw [eqToIso.hom, h _ _ (range_quotientPresheafMap scalars I)]
  exact Subfunctor.toRange_ι _

/-- The inverse comparison recovers a quotient point by the actual algebra quotient lift. -/
theorem quotientKernelIso_inv_app {T : C}
    (p : (quotientKernel scalars I).toFunctor.obj (op T)) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    (quotientKernelIso scalars I).inv.app (op T) p =
      Ideal.Quotient.liftₐ I p.val p.property := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  apply Ideal.Quotient.algHom_ext k
  have h : (quotientKernelIso scalars I).inv ≫ quotientPresheafMap scalars I =
      (quotientKernel scalars I).ι := by
    rw [← quotientKernelIso_hom_ι, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hstage := ConcreteCategory.congr_hom (NatTrans.congr_app h (op T)) p
  change ((quotientKernelIso scalars I).inv.app (op T) p).comp
    (Ideal.Quotient.mkₐ k I) = p.val at hstage
  exact hstage.trans (Ideal.Quotient.liftₐ_comp I p.val p.property).symm

end CategoryTheory.WeilSpectrum

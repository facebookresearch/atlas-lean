/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexKInjectiveProduct

/-!
# Scalar compatibility of quotient Hom-complex products

In a linear category, the independently descended native quotient product respects
the scalar action in both variables. The existing quotient precomposition action is
linear as well, so its KI-earned inverse respects scalars. The computed product through
an actual injective resolution consequently has the same scalar compatibility.

No replacement module dictionary is introduced: every action is the native action on
cochains, cocycles and `CohomologyClass` in the given linear category.
-/

noncomputable section

open CategoryTheory

universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {R : Type*} [Ring R] [Linear R C]
variable {K K' L M : CochainComplex C ℤ}

/-- The quotient product respects the given scalar action in its first argument. -/
theorem smul_comp {a b c : ℤ} (r : R) (α : CohomologyClass K L a)
    (β : CohomologyClass L M b) (h : a + b = c) :
    (r • α).comp β h = r • (α.comp β h) := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨y, rfl⟩ := mk_surjective β
  rw [← mk_smul, comp_mk, comp_mk, ← mk_smul]
  congr 1
  apply Cocycle.ext
  exact Cochain.smul_comp r (x : Cochain K L a) (y : Cochain L M b) h

/-- The quotient product respects the given scalar action in its second argument. -/
theorem comp_smul {a b c : ℤ} (r : R) (α : CohomologyClass K L a)
    (β : CohomologyClass L M b) (h : a + b = c) :
    α.comp (r • β) h = r • (α.comp β h) := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨y, rfl⟩ := mk_surjective β
  rw [← mk_smul, comp_mk, comp_mk, ← mk_smul]
  congr 1
  apply Cocycle.ext
  exact Cochain.comp_smul (x : Cochain K L a) r (y : Cochain L M b) h

/-- The existing quotient precomposition map respects the native scalar action. -/
theorem precomp_smul (f : K' ⟶ K) {n : ℤ} (r : R) (α : CohomologyClass K L n) :
    precomp f (r • α) = r • precomp f α := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  rw [← mk_smul, precomp_mk, precomp_mk, ← mk_smul]
  congr 1
  apply Cocycle.ext
  exact Cochain.comp_smul (Cochain.ofHom f) r (x : Cochain K L n) (zero_add n)

section Commutative

variable {S : Type*} [CommRing S] [Linear S C]

/-- Graded quotient composition as a bilinear map over the given commutative scalar
ring. The values are the already constructed representative-descended product. -/
def linearComp (a b c : ℤ) (h : a + b = c) :
    CohomologyClass K L a →ₗ[S] CohomologyClass L M b →ₗ[S] CohomologyClass K M c where
  toFun α :=
    { toFun := fun β => α.comp β h
      map_add' := fun β β' => comp_add α β β' h
      map_smul' := fun r β => comp_smul r α β h }
  map_add' α α' := by
    ext β
    exact add_comp α α' β h
  map_smul' r α := by
    ext β
    exact smul_comp r α β h

end Commutative

/-- The quotient product distributes over finite sums in its first variable. -/
theorem sum_comp {a b c : ℤ} {J : Type*} [Fintype J]
    (α : J → CohomologyClass K L a) (β : CohomologyClass L M b) (h : a + b = c) :
    (∑ j, α j).comp β h = ∑ j, (α j).comp β h :=
  map_sum ((bilinearComp a b c h).flip β) _ _

/-- The quotient product distributes over finite sums in its second variable. -/
theorem comp_sum {a b c : ℤ} {J : Type*} [Fintype J]
    (α : CohomologyClass K L a) (β : J → CohomologyClass L M b) (h : a + b = c) :
    α.comp (∑ j, β j) h = ∑ j, α.comp (β j) h :=
  map_sum (bilinearComp a b c h α) _ _

end CochainComplex.HomComplex.CohomologyClass

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {R : Type*} [Ring R] [Linear R C]
variable {K K' L : CochainComplex C ℤ}

/-- The KI-earned lifted quotient class respects scalars because actual precomposition
is linear and injective. It is not a separately chosen scalar action on the lift. -/
theorem liftClassOfQuasiIso_smul (η : K' ⟶ K) [QuasiIso η] [L.IsKInjective]
    {n : ℤ} (r : R) (τ : CohomologyClass K' L n) :
    liftClassOfQuasiIso η (r • τ) = r • liftClassOfQuasiIso η τ := by
  apply (precomp_bijective_of_quasiIso η n).injective
  rw [precomp_liftClassOfQuasiIso, precomp_smul, precomp_liftClassOfQuasiIso]

end CochainComplex.HomComplex.CohomologyClass

namespace CategoryTheory.InjectiveResolution

open CochainComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {R : Type*} [Ring R] [Linear R C]
variable {X Y Z : C}

/-- The computed injective-resolution product respects scalars in its first variable. -/
theorem cohomologyClassProduct_smul_left (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℤ} (r : R)
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY IZ (r • σ) τ h = r • cohomologyClassProduct IY IZ σ τ h :=
  CohomologyClass.smul_comp r σ _ h

/-- The computed injective-resolution product respects scalars in its second variable. -/
theorem cohomologyClassProduct_smul_right (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℤ} (r : R)
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY IZ σ (r • τ) h = r • cohomologyClassProduct IY IZ σ τ h := by
  rw [cohomologyClassProduct, CohomologyClass.liftClassOfQuasiIso_smul]
  exact CohomologyClass.comp_smul r σ _ h

/-- The computed injective-resolution product as a bilinear additive map. Its values
are the independently descended product after the actual KI-earned inverse lift. -/
def cohomologyClassProductBilinear (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) (a b c : ℤ) (h : a + b = c) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a →+
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b →+
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IZ.cochainComplex c :=
  AddMonoidHom.mk' (fun σ => AddMonoidHom.mk' (fun τ => cohomologyClassProduct IY IZ σ τ h)
    (fun τ τ' => cohomologyClassProduct_add_right IY IZ σ τ τ' h)) (by
      intro σ σ'
      ext τ
      exact cohomologyClassProduct_add_left IY IZ σ σ' τ h)

section Commutative

variable {S : Type*} [CommRing S] [Linear S C]

/-- The computed product as a bilinear map over the given commutative scalar ring.
All carriers are actual native Hom-complex quotients in the morphism universe `v`. -/
def cohomologyClassProductLinear (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) (a b c : ℤ) (h : a + b = c) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a →ₗ[S]
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b →ₗ[S]
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IZ.cochainComplex c where
  toFun σ :=
    { toFun := fun τ => cohomologyClassProduct IY IZ σ τ h
      map_add' := fun τ τ' => cohomologyClassProduct_add_right IY IZ σ τ τ' h
      map_smul' := fun r τ => cohomologyClassProduct_smul_right IY IZ r σ τ h }
  map_add' σ σ' := by
    ext τ
    exact cohomologyClassProduct_add_left IY IZ σ σ' τ h
  map_smul' r σ := by
    ext τ
    exact cohomologyClassProduct_smul_left IY IZ r σ τ h

end Commutative

end CategoryTheory.InjectiveResolution

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientFamilyCoherence

/-!
# Coefficient endomorphism rings on supplied models

Let $F$ be an additive functor preserving homology and projectives between abelian
categories, and let $P,Q$ be supplied projective-resolution families. Augmented
identity comparisons give the coefficient action $a\mapsto K_a$ from natural
endomorphisms of $F$ to natural endomorphisms of $\widehat QF$.

This is a ring homomorphism. It agrees with the existing whiskered coefficient
action on the supplied-model functor, and therefore preserves addition, products
and every natural power. The given chain comparisons provide its original
component representatives.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F : C ⥤ D} [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
variable (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Z : D, ProjectiveResolution Z)
variable (ψ : ∀ X : C, ProjectiveResolution.Hom (Q (F.obj X))
  (F.mapProjectiveResolution (P X)) (𝟙 (F.obj X)))
variable (φ : ∀ X : C, ProjectiveResolution.Hom (F.mapProjectiveResolution (P X))
  (Q (F.obj X)) (𝟙 (F.obj X)))

/-- For supplied projective-resolution families and an additive functor $F$
preserving homology and projectives, the zero coefficient transformation induces
the zero family map $K_0=0$ through any augmented identity comparisons.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_zero :
    coefficientConjugateFamilyNatTrans P Q Q ψ φ (0 : F ⟶ F) = 0 := by
  ext X
  have h : ((0 : F ⟶ F).mapProjectiveResolution (P X)).hom = 0 := by
    ext n
    rfl
  change (HomotopyCategory.quotient D _).map
      ((ψ X).hom ≫ ((0 : F ⟶ F).mapProjectiveResolution (P X)).hom ≫ (φ X).hom) = 0
  simp only [h, zero_comp, comp_zero, Functor.map_zero]

/-- Let $P,Q$ be supplied projective-resolution families and $F$ an additive functor
preserving homology and projectives. The action $a\mapsto K_a$ through given
augmented identity comparisons is a ring homomorphism
$\operatorname{End}(F)\to\operatorname{End}(\widehat QF)$.

Source: derived here.
-/
def coefficientConjugateFamilyEndRingHom : End F →+* End (F ⋙ suppliedModels Q) where
  toFun a := End.of (coefficientConjugateFamilyNatTrans P Q Q ψ φ a.asHom)
  map_one' := by
    apply End.ext
    change coefficientConjugateFamilyNatTrans P Q Q ψ φ (1 : End F).asHom =
      (1 : End (F ⋙ suppliedModels Q)).asHom
    rw [End.one_asHom, End.one_asHom]
    exact coefficientConjugateFamilyNatTrans_id P Q ψ φ
  map_mul' a b := by
    apply End.ext
    change coefficientConjugateFamilyNatTrans P Q Q ψ φ (a * b).asHom =
      (End.of (coefficientConjugateFamilyNatTrans P Q Q ψ φ a.asHom) *
        End.of (coefficientConjugateFamilyNatTrans P Q Q ψ φ b.asHom)).asHom
    rw [End.mul_asHom, End.mul_asHom]
    exact (coefficientConjugateFamilyNatTrans_comp
      (P := P) (QF := Q) (QG := Q) (QH := Q)
      (ψF := ψ) (φG := φ) (ψG := ψ) (φH := φ) b.asHom a.asHom).symm
  map_zero' := by
    apply End.ext
    have hs : (0 : End F).asHom = 0 := (End.addEquiv (X := F)).map_zero
    have ht : (0 : End (F ⋙ suppliedModels Q)).asHom = 0 :=
      (End.addEquiv (X := F ⋙ suppliedModels Q)).map_zero
    change coefficientConjugateFamilyNatTrans P Q Q ψ φ (0 : End F).asHom =
      (0 : End (F ⋙ suppliedModels Q)).asHom
    rw [hs, ht]
    exact coefficientConjugateFamilyNatTrans_zero P Q ψ φ
  map_add' a b := by
    apply End.ext
    have hs : (a + b).asHom = a.asHom + b.asHom := (End.addEquiv (X := F)).map_add a b
    have ht : (End.of (coefficientConjugateFamilyNatTrans P Q Q ψ φ a.asHom) +
        End.of (coefficientConjugateFamilyNatTrans P Q Q ψ φ b.asHom)).asHom =
      coefficientConjugateFamilyNatTrans P Q Q ψ φ a.asHom +
        coefficientConjugateFamilyNatTrans P Q Q ψ φ b.asHom :=
      (End.addEquiv (X := F ⋙ suppliedModels Q)).map_add _ _
    change coefficientConjugateFamilyNatTrans P Q Q ψ φ (a + b).asHom =
      (End.of (coefficientConjugateFamilyNatTrans P Q Q ψ φ a.asHom) +
        End.of (coefficientConjugateFamilyNatTrans P Q Q ψ φ b.asHom)).asHom
    rw [hs, ht]
    exact coefficientConjugateFamilyNatTrans_add P Q Q ψ φ a.asHom b.asHom

/-- For projective-resolution families $P,Q$, an additive homology- and
projective-preserving functor $F$, and augmented identity comparisons, the ring
action of $a\in\operatorname{End}(F)$ has underlying natural transformation $K_a$.

Source: derived here.
-/
@[simp] theorem coefficientConjugateFamilyEndRingHom_asHom (a : End F) :
    (coefficientConjugateFamilyEndRingHom P Q ψ φ a).asHom =
      coefficientConjugateFamilyNatTrans P Q Q ψ φ a.asHom := rfl

/-- For supplied projective-resolution families and an additive coefficient functor
$F$ preserving homology and projectives, the given-comparison ring action of
$a\in\operatorname{End}(F)$ agrees with the existing whiskered action
$\widehat Q(a)$ on the supplied-model functor.

Source: derived here.
-/
theorem coefficientConjugateFamilyEndRingHom_whisker (a : End F) :
    (coefficientConjugateFamilyEndRingHom P Q ψ φ a).asHom =
      Functor.whiskerRight a.asHom (suppliedModels Q) := by
  rw [coefficientConjugateFamilyEndRingHom_asHom,
    coefficientConjugateFamilyNatTrans_canonical, suppliedComparison_self_hom]
  ext X
  change (suppliedModels Q).map (a.asHom.app X) ≫ 𝟙 _ =
    (suppliedModels Q).map (a.asHom.app X)
  exact Category.comp_id _

/-- For a coefficient endomorphism $a$ of an additive homology- and
projective-preserving functor $F$, the given-comparison family ring action retains
every natural power: $K(a^k)=K(a)^k$.

Source: derived here.
-/
theorem coefficientConjugateFamilyEndRingHom_pow (a : End F) (k : ℕ) :
    coefficientConjugateFamilyEndRingHom P Q ψ φ (a ^ k) =
      (coefficientConjugateFamilyEndRingHom P Q ψ φ a) ^ k :=
  (coefficientConjugateFamilyEndRingHom P Q ψ φ).map_pow a k

end CategoryTheory.ProjectiveResolution

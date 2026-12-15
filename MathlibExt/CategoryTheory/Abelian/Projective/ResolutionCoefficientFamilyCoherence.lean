/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientFamilyNaturality

/-!
# Coherence of supplied-family coefficient transformations

For supplied projective-resolution families and a coefficient transformation
$\tau:F\Rightarrow G$, the family map $K_\tau$ obtained from the actual augmented
comparisons has the canonical description
$K_\tau=c_{Q^F,Q^G}G\circ\widehat Q^F\tau$. Here $\widehat Q$ is the existing
supplied-model functor and $c$ its existing family comparison.

Identity, addition and composition of coefficients are retained as equalities of
natural transformations. For a natural endomorphism $a$ of $F$, one has
$K_{a^k}=K_a^k$ for every natural $k$. The comparison choices enter the literal chain
maps, while the coherence laws hold for their actual homotopy classes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable (P : ∀ X : C, ProjectiveResolution X)
variable (QF QG : ∀ Z : D, ProjectiveResolution Z)
variable (ψF : ∀ X : C, ProjectiveResolution.Hom (QF (F.obj X))
  (F.mapProjectiveResolution (P X)) (𝟙 (F.obj X)))
variable (φG : ∀ X : C, ProjectiveResolution.Hom (G.mapProjectiveResolution (P X))
  (QG (G.obj X)) (𝟙 (G.obj X)))

/-- Let $P,Q^F,Q^G$ be projective-resolution families, $F,G$ additive functors
preserving homology and projectives, and $\tau:F\Rightarrow G$. The family map built
from augmented comparisons is $K_\tau=c_{Q^F,Q^G}G\circ\widehat Q^F\tau$, where
$\widehat Q$ and $c$ are the existing supplied-model functors and their comparison.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_canonical (τ : F ⟶ G) :
    coefficientConjugateFamilyNatTrans P QF QG ψF φG τ =
      Functor.whiskerRight τ (suppliedModels QF) ≫
        Functor.whiskerLeft G (suppliedComparison QF QG).hom := by
  ext X
  let a := liftHom (τ.app X) (QF (F.obj X)) (QF (G.obj X))
  let b := liftHom (𝟙 (G.obj X)) (QF (G.obj X)) (QG (G.obj X))
  let c := (a.comp b).cast (Category.comp_id (τ.app X))
  change (coefficientConjugateFamilyNatTrans P QF QG ψF φG τ).app X =
    (suppliedModels QF).map (τ.app X) ≫ (suppliedComparison QF QG).hom.app (G.obj X)
  rw [suppliedModels_map_of_hom QF a, suppliedComparison_hom_app_of_hom QF QG _ b]
  calc
    _ = (HomotopyCategory.quotient D _).map c.hom :=
      coefficientConjugateFamilyNatTrans_app_of_hom P QF QG ψF φG τ X c
    _ = _ := (HomotopyCategory.quotient D _).map_comp _ _

/-- For supplied projective-resolution families, additive homology- and
projective-preserving coefficient functors, and transformations $\tau,\sigma:F\Rightarrow G$,
the transported family maps satisfy $K_{\tau+\sigma}=K_\tau+K_\sigma$.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_add (τ σ : F ⟶ G) :
    coefficientConjugateFamilyNatTrans P QF QG ψF φG (τ + σ) =
      coefficientConjugateFamilyNatTrans P QF QG ψF φG τ +
        coefficientConjugateFamilyNatTrans P QF QG ψF φG σ := by
  ext X
  have hsum : ((τ + σ).mapProjectiveResolution (P X)).hom =
      (τ.mapProjectiveResolution (P X)).hom + (σ.mapProjectiveResolution (P X)).hom := by
    ext n
    rfl
  change (HomotopyCategory.quotient D _).map
      ((ψF X).hom ≫ ((τ + σ).mapProjectiveResolution (P X)).hom ≫ (φG X).hom) =
    (HomotopyCategory.quotient D _).map
      ((ψF X).hom ≫ (τ.mapProjectiveResolution (P X)).hom ≫ (φG X).hom) +
    (HomotopyCategory.quotient D _).map
      ((ψF X).hom ≫ (σ.mapProjectiveResolution (P X)).hom ≫ (φG X).hom)
  rw [hsum, Preadditive.add_comp, Preadditive.comp_add, Functor.map_add]

section Identity

variable (φF : ∀ X : C, ProjectiveResolution.Hom (F.mapProjectiveResolution (P X))
  (QF (F.obj X)) (𝟙 (F.obj X)))

/-- For a projective-resolution family and any augmented identity comparisons
between its mapped $F$ models and $Q^F$, the identity coefficient induces
$K_{1_F}=1_{\widehat Q^F F}$ in the homotopy category.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_id :
    coefficientConjugateFamilyNatTrans P QF QF ψF φF (𝟙 F) =
      𝟙 (F ⋙ suppliedModels QF) := by
  ext X
  rw [coefficientConjugateFamilyNatTrans_app_of_hom P QF QF ψF φF (𝟙 F) X
    (ProjectiveResolution.Hom.id (QF (F.obj X)))]
  exact (HomotopyCategory.quotient D _).map_id _

end Identity

section Composition

variable {H : C ⥤ D} [H.Additive] [H.PreservesHomology] [H.PreservesProjectiveObjects]
variable (QH : ∀ Z : D, ProjectiveResolution Z)
variable (ψG : ∀ X : C, ProjectiveResolution.Hom (QG (G.obj X))
  (G.mapProjectiveResolution (P X)) (𝟙 (G.obj X)))
variable (φH : ∀ X : C, ProjectiveResolution.Hom (H.mapProjectiveResolution (P X))
  (QH (H.obj X)) (𝟙 (H.obj X)))

/-- For supplied projective-resolution families and additive homology- and
projective-preserving coefficient functors $F,G,H$, transformations
$\tau:F\Rightarrow G$ and $\sigma:G\Rightarrow H$ satisfy $K_\sigma K_\tau=K_{\sigma\tau}$.
Both maps retain their given augmented comparison representatives before quotienting.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    coefficientConjugateFamilyNatTrans P QF QG ψF φG τ ≫
        coefficientConjugateFamilyNatTrans P QG QH ψG φH σ =
      coefficientConjugateFamilyNatTrans P QF QH ψF φH (τ ≫ σ) := by
  ext X
  let a := coefficientConjugateHom (P X) (QF (F.obj X)) (QG (G.obj X))
    (ψF X) (φG X) τ
  let b := coefficientConjugateHom (P X) (QG (G.obj X)) (QH (H.obj X))
    (ψG X) (φH X) σ
  let c : ProjectiveResolution.Hom (QF (F.obj X)) (QH (H.obj X)) ((τ ≫ σ).app X) :=
    a.comp b
  change (HomotopyCategory.quotient D _).map a.hom ≫
      (HomotopyCategory.quotient D _).map b.hom =
    (coefficientConjugateFamilyNatTrans P QF QH ψF φH (τ ≫ σ)).app X
  calc
    _ = (HomotopyCategory.quotient D _).map c.hom :=
      ((HomotopyCategory.quotient D _).map_comp _ _).symm
    _ = _ := (coefficientConjugateFamilyNatTrans_app_of_hom
      P QF QH ψF φH (τ ≫ σ) X c).symm

end Composition

section Powers

variable (φF : ∀ X : C, ProjectiveResolution.Hom (F.mapProjectiveResolution (P X))
  (QF (F.obj X)) (𝟙 (F.obj X)))

/-- For a supplied projective-resolution family, additive coefficient functor $F$
preserving homology and projectives, and natural endomorphism $a\in\operatorname{End}(F)$,
the family coefficient action retains every natural power: $K_{a^k}=K_a^k$.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_pow (a : End F) (k : ℕ) :
    coefficientConjugateFamilyNatTrans P QF QF ψF φF (a ^ k).asHom =
      (End.of (coefficientConjugateFamilyNatTrans P QF QF ψF φF a.asHom) ^ k).asHom := by
  induction k with
  | zero =>
    simpa only [pow_zero, End.one_asHom] using
      coefficientConjugateFamilyNatTrans_id P QF ψF φF
  | succ k hk =>
    rw [pow_succ, End.mul_asHom,
      ← coefficientConjugateFamilyNatTrans_comp
        (P := P) (QF := QF) (QG := QF) (QH := QF)
        (ψF := ψF) (φG := φF) (ψG := ψF) (φH := φF), hk,
      pow_succ, End.mul_asHom]

end Powers

end CategoryTheory.ProjectiveResolution

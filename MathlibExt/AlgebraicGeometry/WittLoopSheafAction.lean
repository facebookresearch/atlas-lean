/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittQuotientActionModels
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Sites.Monoidal
import MathlibExt.CategoryTheory.Sites.SheafificationUnit

/-!
# Sheafifying the action on the Witt Grassmannian

Products preserve sheafification equivalences, so the original action extends uniquely in its
second variable. Every section locally comes from the presheaf quotient, allowing the unit and
associativity laws to be checked there.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittQuotientActionModels

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite MonoidalCategory
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open RelativeWittLoopTests RelativeWittLoopCorrespondences

private theorem extendInSecond {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (K Q : Cᵒᵖ ⥤ Type 1) (a : K ⊗ Q ⟶ Q) :
    ∃ b : K ⊗ sheafify J Q ⟶ sheafify J Q, (K ◁ toSheafify J Q) ≫ b = a ≫ toSheafify J Q :=
  ((GrothendieckTopology.W.whiskerLeft (J.W_toSheafify Q) K) _
    ((presheafToSheaf J (Type 1)).obj Q).property).surjective _

private theorem eqOnRepresentatives {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (Q : Cᵒᵖ ⥤ Type 1) (T : Cᵒᵖ) (x y z : (sheafify J Q).obj T)
    (h : ∀ {U : Cᵒᵖ} (f : T ⟶ U) (v : Q.obj U),
      (sheafify J Q).map f x = (toSheafify J Q).app U v →
      (sheafify J Q).map f y = (sheafify J Q).map f z) : y = z := by
  have : Presheaf.IsLocallySurjective J (toSheafify J Q) :=
    Presheaf.isLocallySurjective_toAbstractSheafify_large.{1, 0, 0} Q
  apply (((presheafToSheaf J (Type 1)).obj Q).property.isSheafFor _
    (Presheaf.imageSieve_mem J (toSheafify J Q) x)).isSeparatedFor.ext
  rintro U f ⟨v, hv⟩
  exact h f.op v hv.symm

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (B : Type) [CommRing B]
  [Algebra (WittVector p k) B] (pi : B) (G : Over (Spec (.of B))) [GrpObj G]

/-- A left action on the raw quotient induces a left action on its fpqc sheafification, with the
same action on every original section. The loop group sheaf has its prescribed point groups.

Sources: Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
arXiv:1407.8519v3, §1.1.2, defines the Witt Grassmannian for a smooth affine group scheme.
Here the given raw action extends by sheafification assuming fpqc descent of the loop group,
without assuming smoothness or affineness. -/
public def sheafifyLeftMultiplication (H : LoopDescent p k B pi G) (A : RawLeftAction p k B pi G) :
    SheafLeftAction p k B pi G H A := by
  let J := fpqcTopology p k
  let F := (opOpEquivalence (PerfectAlgebra p k)).functor
  let Q := F ⋙ grassmannianPresheaf p k B pi G
  let K := (groupSets J (loopGroupSheaf p k B pi G H)).obj
  let a₀ : K ⊗ Q ⟶ Q := Functor.whiskerLeft F A.action
  let ext := extendInSecond J K Q a₀
  let a := ext.choose
  have norm (T) (g : K.obj T) (x : Q.obj T) :
      a.app T (g, (toSheafify J Q).app T x) =
        (toSheafify J Q).app T (A.action.app T.unop.unop (g, x)) :=
    congrArg (fun t : K ⊗ Q ⟶ sheafify J Q ↦ t.app T (g, x)) ext.choose_spec
  have nat {T U} (f : T ⟶ U) (g : K.obj T) (x : (sheafify J Q).obj T) :
      (sheafify J Q).map f (a.app T (g, x)) =
        a.app U (K.map f g, (sheafify J Q).map f x) :=
    (congrArg (fun t : (K ⊗ sheafify J Q).obj T ⟶ (sheafify J Q).obj U ↦ t (g, x))
      (a.naturality f)).symm
  refine { action := a, normalized := fun R g x ↦ norm (op (op R)) g x, unit := ?_,
           associative := ?_ }
  · intro T x
    change a.app T ((1 : (loopGroups p k B pi G).obj T), x) = x
    apply eqOnRepresentatives J Q T x
    intro U f v hv
    have hone : K.map f (1 : (loopGroups p k B pi G).obj T) =
        (1 : (loopGroups p k B pi G).obj U) := map_one ((loopGroups p k B pi G).map f).hom
    erw [nat f 1 x, hone, hv, norm]
    exact congrArg _ (A.unit U.unop.unop v)
  · intro T g h x
    change a.app T (g * h, x) = a.app T (g, a.app T (h, x))
    apply eqOnRepresentatives J Q T x
    intro U f v hv
    have hmul : K.map f (g * h) =
        ((loopGroups p k B pi G).map f g) * ((loopGroups p k B pi G).map f h) :=
      map_mul ((loopGroups p k B pi G).map f).hom g h
    erw [nat f (g * h) x, nat f g (a.app T (h, x)), nat f h x, hmul, hv, norm, norm, norm]
    exact congrArg _ (A.associative U.unop.unop _ _ v)

end MathlibExt.AlgebraicGeometry.WittQuotientActionModels

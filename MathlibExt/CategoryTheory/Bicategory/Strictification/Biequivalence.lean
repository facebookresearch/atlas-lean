/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
public import MathlibExt.CategoryTheory.Bicategory.Strictification.Singleton

/-!
# Evaluation and singleton are biequivalences

Both specified string-comparison pseudofunctors satisfy the native biequivalence
criterion: they are biessentially surjective and their hom functors are category
equivalences. The proofs retain the specified evaluation/singleton hom functors,
unit and counit isomorphisms, and both hom-category triangle laws.

This is bicategory strictification by the local/object criterion. The stronger
specified biadjoint comparison and tricategory Gray strictification are separate.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The full local evaluation functor is the forward functor of the actual
specified hom equivalence. All its chosen inverse/comparison data are retained. -/
theorem evaluationPseudofunctor_chosen_local_functor (a b : B) :
    @PrelaxFunctor.mapFunctor (Paths B) (@stringBicategory B instB) B instB
        (@Pseudofunctor.toPrelaxFunctor (Paths B) (@stringBicategory B instB) B instB
          (@evaluationPseudofunctor B instB))
        (a : Paths B) (b : Paths B) =
      (@homEquivalence B instB a b).functor :=
  (@evaluationPseudofunctor_mapFunctor B instB a b).trans
    (@homEquivalence_functor B instB a b).symm

/-- Local equivalence uses the same specified category equivalence and the
whole local-functor equality, not only equality of object maps. -/
theorem evaluationPseudofunctor_local_isEquivalence (a b : B) :
    @Functor.IsEquivalence
      (@HomCategory B instB a b)
      ((@stringBicategory B instB).homCategory (a : Paths B) (b : Paths B))
      (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
      (instB.homCategory a b)
      (@PrelaxFunctor.mapFunctor (Paths B) (@stringBicategory B instB) B instB
        (@Pseudofunctor.toPrelaxFunctor (Paths B) (@stringBicategory B instB) B instB
          (@evaluationPseudofunctor B instB))
        (a : Paths B) (b : Paths B)) := by
  let CS : Category.{w} (@HomCategory B instB a b) :=
    (@stringBicategory B instB).homCategory (a : Paths B) (b : Paths B)
  let CT : Category.{w} (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) :=
    instB.homCategory a b
  have hFunctor := @evaluationPseudofunctor_chosen_local_functor B instB a b
  exact Eq.mpr
    (congrArg
      (fun G : @Functor (@HomCategory B instB a b) CS
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CT =>
        @Functor.IsEquivalence (@HomCategory B instB a b) CS
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CT G)
      hFunctor)
    (@CategoryTheory.Equivalence.isEquivalence_functor
      (@HomCategory B instB a b) CS
      (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CT
      (@homEquivalence B instB a b))

/-- Every target object is literally an image object, equipped with the
actual native identity adjoint equivalence in the original bicategory. -/
theorem evaluationPseudofunctor_biessentiallySurjective :
    @Pseudofunctor.IsBiessentiallySurjective
      (Paths B) (@stringBicategory B instB) B instB
      (@evaluationPseudofunctor B instB) := by
  intro b
  refine ⟨(b : Paths B), ?_⟩
  change @Bicategory.IsEquivalent B instB b b
  exact ⟨@Bicategory.Equivalence.id B instB b⟩

/-- The actual evaluation is a biequivalence by the native criterion.
No inverse pseudofunctor or strictness of the original bicategory is assumed. -/
theorem evaluationPseudofunctor_isBiequivalence :
    @Pseudofunctor.IsBiequivalence
      (Paths B) (@stringBicategory B instB) B instB
      (@evaluationPseudofunctor B instB) := by
  let objectProof := @evaluationPseudofunctor_biessentiallySurjective B instB
  let localProofs (a b : B) :=
    @evaluationPseudofunctor_local_isEquivalence B instB a b
  let : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
  exact {
    biessSurj := objectProof
    localEquivalence a b := localProofs (a : B) (b : B)
  }

/-- The chosen local inverse, unit and counit are the original specified
values. The same full equivalence also retains both of its triangle proofs. -/
theorem evaluationPseudofunctor_chosen_local_data (a b : B) :
    let e := @homEquivalence B instB a b
    e.functor =
        @PrelaxFunctor.mapFunctor (Paths B) (@stringBicategory B instB) B instB
          (@Pseudofunctor.toPrelaxFunctor (Paths B) (@stringBicategory B instB) B instB
            (@evaluationPseudofunctor B instB))
          (a : Paths B) (b : Paths B) ∧
      e.inverse = @singletonFunctor B instB a b ∧
      e.unitIso = @unitIso B instB a b ∧
      e.counitIso = @counitIso B instB a b := by
  dsimp only
  exact ⟨(@evaluationPseudofunctor_chosen_local_functor B instB a b).symm,
    rfl, rfl, rfl⟩

/-- The original chosen hom-category triangle, expressed using the actual
local functor of the completed evaluation pseudofunctor. -/
theorem evaluationPseudofunctor_local_unit_triangle
    (a b : B) (p : HomCategory a b) :
    let CS : Category.{w} (@HomCategory B instB a b) :=
      (@stringBicategory B instB).homCategory (a : Paths B) (b : Paths B)
    let CT : Category.{w} (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) :=
      instB.homCategory a b
    let H : @Functor (@HomCategory B instB a b) CS
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CT :=
      @PrelaxFunctor.mapFunctor (Paths B) (@stringBicategory B instB) B instB
        (@Pseudofunctor.toPrelaxFunctor (Paths B) (@stringBicategory B instB) B instB
          (@evaluationPseudofunctor B instB))
        (a : Paths B) (b : Paths B)
    let q : @HomCategory B instB a b :=
      (@singletonFunctor B instB a b).obj (@pathEval B instB a b p)
    let ep := @Functor.obj (@HomCategory B instB a b) CS
      (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CT H p
    let eq := @Functor.obj (@HomCategory B instB a b) CS
      (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CT H q
    @CategoryStruct.comp (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        CT.toCategoryStruct ep eq ep
        (@Functor.map (@HomCategory B instB a b) CS
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CT H p q
          ((@unitIso B instB a b).hom.app p))
        ((@counitIso B instB a b).hom.app ep) =
      @CategoryStruct.id (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        CT.toCategoryStruct ep := by
  change
    (@evaluationFunctor B instB a b).map ((@unitIso B instB a b).hom.app p) ≫
        (@counitIso B instB a b).hom.app (@pathEval B instB a b p) =
      𝟙 (@pathEval B instB a b p)
  exact @homEquivalence_functor_triangle B instB a b p

end CategoryTheory.Bicategory.StrictificationHom

namespace CategoryTheory.Bicategory.StrictificationHom

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The complete local singleton action is the chosen inverse functor of the
existing specified hom equivalence. -/
theorem singletonPseudofunctor_chosen_local_functor (a b : B) :
    @PrelaxFunctor.mapFunctor B instB (Paths B) (@stringBicategory B instB)
        (@Pseudofunctor.toPrelaxFunctor B instB (Paths B)
          (@stringBicategory B instB) (@singletonPseudofunctor B instB)) a b =
      (@homEquivalence B instB a b).inverse :=
  (@singletonPseudofunctor_mapFunctor B instB a b).trans
    (@homEquivalence_inverse B instB a b).symm

/-- Local equivalence uses the same specified category equivalence and the
whole local-functor equality, not merely equality of object maps. -/
theorem singletonPseudofunctor_local_isEquivalence (a b : B) :
    @Functor.IsEquivalence
      (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
      (instB.homCategory a b)
      (@HomCategory B instB a b)
      ((@stringBicategory B instB).homCategory
        (a : Paths B) (b : Paths B))
      (@PrelaxFunctor.mapFunctor B instB (Paths B)
        (@stringBicategory B instB)
        (@Pseudofunctor.toPrelaxFunctor B instB (Paths B)
          (@stringBicategory B instB) (@singletonPseudofunctor B instB)) a b) := by
  let CS : Category.{w}
      (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) :=
    instB.homCategory a b
  let CT : Category.{w} (@HomCategory B instB a b) :=
    (@stringBicategory B instB).homCategory
      (a : Paths B) (b : Paths B)
  have hFunctor :=
    @singletonPseudofunctor_chosen_local_functor B instB a b
  exact Eq.mpr
    (congrArg
      (fun G : @Functor
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CS
          (@HomCategory B instB a b) CT =>
        @Functor.IsEquivalence
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CS
          (@HomCategory B instB a b) CT G)
      hFunctor)
    (@CategoryTheory.Equivalence.isEquivalence_inverse
      (@HomCategory B instB a b) CT
      (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) CS
      (@homEquivalence B instB a b))

/-- Every string-bicategory object is literally in the singleton image and is
equipped with the native identity adjoint equivalence. -/
theorem singletonPseudofunctor_biessentiallySurjective :
    @Pseudofunctor.IsBiessentiallySurjective
      B instB (Paths B) (@stringBicategory B instB)
      (@singletonPseudofunctor B instB) := by
  intro p
  refine ⟨(p : B), ?_⟩
  change @Bicategory.IsEquivalent
    (Paths B) (@stringBicategory B instB) p p
  exact ⟨@Bicategory.Equivalence.id
    (Paths B) (@stringBicategory B instB) p⟩

/-- The actual singleton pseudofunctor is a biequivalence by the native
biessential-surjectivity and local-equivalence criterion. -/
theorem singletonPseudofunctor_isBiequivalence :
    @Pseudofunctor.IsBiequivalence
      B instB (Paths B) (@stringBicategory B instB)
      (@singletonPseudofunctor B instB) := by
  let objectProof :=
    @singletonPseudofunctor_biessentiallySurjective B instB
  let localProofs (a b : B) :=
    @singletonPseudofunctor_local_isEquivalence B instB a b
  let : Bicategory.{w, max u v} (Paths B) :=
    @stringBicategory B instB
  exact {
    biessSurj := objectProof
    localEquivalence a b := localProofs a b
  }

/-- The local equivalence criterion retains the original specified inverse,
forward functor, unit, and counit. Its two triangle theorems therefore remain
`homEquivalence_functor_triangle` and `homEquivalence_inverse_triangle`. -/
theorem singletonPseudofunctor_chosen_local_data (a b : B) :
    let e := @homEquivalence B instB a b
    e.inverse =
        @PrelaxFunctor.mapFunctor B instB (Paths B)
          (@stringBicategory B instB)
          (@Pseudofunctor.toPrelaxFunctor B instB (Paths B)
            (@stringBicategory B instB)
            (@singletonPseudofunctor B instB)) a b ∧
      e.functor = @evaluationFunctor B instB a b ∧
      e.unitIso = @unitIso B instB a b ∧
      e.counitIso = @counitIso B instB a b := by
  dsimp only
  exact ⟨
    (@singletonPseudofunctor_chosen_local_functor B instB a b).symm,
    rfl, rfl, rfl
  ⟩

end CategoryTheory.Bicategory.StrictificationHom

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExtTest.CategoryTheory.Abelian.RightDerived.HomZ3PositiveFixture
import MathlibExt.CategoryTheory.Abelian.RightDerived.FilteredColimits
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Tactic

/-!
# Positive right-derived classes in a filtered functor sequence

The index is the preorder category of natural numbers, which has no terminal object.
Every functor is `Hom_ℤ(ℤ/3,-)` and each successive transition is multiplication by two.
The degree-one quotient-identity boundary is formed before the derived diagram injection.
A cocone detects the first two injections as the distinct classes `x` and `2x`.
The public exact-colimit comparison reads those actual injected classes in degree one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomZ3PositiveFixture

namespace RightDerivedPositiveFilteredColimitTests

private abbrev A := AdditiveFunctor.of F

private theorem three_smul_hom (X : C) (f : Q ⟶ X) : (3 : ℤ) • f = 0 := by
  have hQ : (3 : ℤ) • (𝟙 Q : Q ⟶ Q) = 0 := by
    ext x
    change (3 : ℤ) • x = 0
    rw [zsmul_eq_mul]
    change (3 : ZMod 3) * (x : ZMod 3) = 0
    rw [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, zero_mul]
  calc
    (3 : ℤ) • f = ((3 : ℤ) • 𝟙 Q) ≫ f := by simp
    _ = 0 := by rw [hQ, zero_comp]

private def twiceEnd : A ⟶ A := ObjectProperty.homMk twice

private theorem twiceEnd_square : twiceEnd ≫ twiceEnd = 𝟙 A := by
  ext X f
  let g : Q ⟶ X := f
  change (2 : ℤ) • ((2 : ℤ) • g) = g
  calc
    (2 : ℤ) • ((2 : ℤ) • g) = (3 : ℤ) • g + g := by abel
    _ = g := by rw [three_smul_hom X g]; simp

private def twiceIso : A ≅ A where
  hom := twiceEnd
  inv := twiceEnd
  hom_inv_id := twiceEnd_square
  inv_hom_id := twiceEnd_square

private def trivialization (n : ℕ) : A ≅ A :=
  if Even n then Iso.refl A else twiceIso

private theorem trivialization_zero : trivialization 0 = Iso.refl A := by
  simp [trivialization]

private theorem trivialization_one : trivialization 1 = twiceIso := by
  simp [trivialization]

private def Phi : ℕ ⥤ (C ⥤+ E) where
  obj _ := A
  map {i j} _ := (trivialization i).hom ≫ (trivialization j).inv
  map_id i := by simp
  map_comp f g := by simp [Category.assoc]

private theorem Phi_transition (n : ℕ) :
    (Phi.map (homOfLE (Nat.le_succ n))).hom = twice := by
  change ((trivialization n).hom ≫ (trivialization (n + 1)).inv).hom = twice
  by_cases hn : Even n
  · have hs : ¬ Even (n + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hn
    simp only [trivialization, ite_eq_left hn, ite_eq_right hs, Iso.refl_hom,
      Category.id_comp]
    rfl
  · have hs : Even (n + 1) := Nat.even_add_one.mpr hn
    simp only [trivialization, ite_eq_right hn, ite_eq_left hs, Iso.refl_inv,
      Category.comp_id]
    rfl

private theorem no_terminal_vertex (n : ℕ) : ¬ Nonempty (IsTerminal n) := by
  rintro ⟨h⟩
  have hle : n + 1 ≤ n := leOfHom (h.from (n + 1))
  omega

private instance (j : ℕ) : ((RightDerivedColimit.underlying Phi).obj j).Additive := by
  change F.Additive
  infer_instance

private instance : (colimit (RightDerivedColimit.underlying Phi)).Additive :=
  RightDerivedColimit.underlying_colimit_additive Phi

private abbrev D := RightDerivedDiagram.diagram Phi 1

private def detectingCocone : Cocone D where
  pt := F.rightDerived 1
  ι :=
    { app n := (RightDerivedDiagram.degreeFamily 1).map (trivialization n).hom
      naturality {i j} f := by
        change (RightDerivedDiagram.degreeFamily 1).map
            ((trivialization i).hom ≫ (trivialization j).inv) ≫
              (RightDerivedDiagram.degreeFamily 1).map (trivialization j).hom =
            (RightDerivedDiagram.degreeFamily 1).map (trivialization i).hom
        rw [← Functor.map_comp]
        simp [Category.assoc] }

private def detector : colimit D ⟶ F.rightDerived 1 := colimit.desc D detectingCocone

private def diagramClass (j : ℕ) : (colimit D).obj Z :=
  (colimit.ι D j).app Z rawClass

private theorem detector_class (j : ℕ) :
    detector.app Z (diagramClass j) =
      ((RightDerivedDiagram.degreeFamily 1).map (trivialization j).hom).app Z rawClass := by
  have h : colimit.ι D j ≫ detector = detectingCocone.ι.app j :=
    colimit.ι_desc detectingCocone j
  have hz := congrArg (fun t : colimit D ⟶ F.rightDerived 1 => t.app Z) h
  exact ConcreteCategory.congr_hom hz rawClass

private theorem detector_zero : detector.app Z (diagramClass 0) = rawClass := by
  have h := detector_class 0
  rw [trivialization_zero] at h
  simpa [id] using h

private theorem detector_one :
    detector.app Z (diagramClass 1) = (2 : ℕ) • rawClass := by
  have h := detector_class 1
  rw [trivialization_one] at h
  change detector.app Z (diagramClass 1) = (NatTrans.rightDerived twice 1).app Z rawClass at h
  exact h.trans derived_twice_value

-- These are the actual derived injection maps. Their definition does not use the comparison.
private def stageClass (j : ℕ) :
    ((colimit (RightDerivedColimit.underlying Phi)).rightDerived 1).obj Z :=
  (NatTrans.rightDerived (colimit.ι (RightDerivedColimit.underlying Phi) j) 1).app Z rawClass

private theorem comparison_stage (j : ℕ) :
    (RightDerivedColimit.comparison Phi 1).hom.app Z (stageClass j) = diagramClass j := by
  have h := congrArg (fun t => t.app Z)
    (RightDerivedColimit.rightDerived_ι_comparison_hom Phi 1 j)
  exact ConcreteCategory.congr_hom h rawClass

private theorem stage_zero_ne_zero : stageClass 0 ≠ 0 := by
  intro hzero
  have h := comparison_stage 0
  rw [hzero, map_zero] at h
  have hd := detector_zero
  rw [← h, map_zero] at hd
  exact rawClass_ne_zero hd.symm

private theorem stage_one_ne_zero_stage : stageClass 1 ≠ stageClass 0 := by
  intro h
  have hd := congrArg
    (fun x => detector.app Z ((RightDerivedColimit.comparison Phi 1).hom.app Z x)) h
  rw [comparison_stage 1, comparison_stage 0, detector_one, detector_zero] at hd
  exact twice_rawClass_ne_self hd

private theorem stage_zero_three : (3 : ℕ) • stageClass 0 = 0 := by
  let x : (((RightDerivedColimit.underlying Phi).obj 0).rightDerived 1).obj Z := rawClass
  have hx : (3 : ℕ) • x = 0 := rawClass_three
  change (3 : ℕ) •
    ((NatTrans.rightDerived (colimit.ι (RightDerivedColimit.underlying Phi) 0) 1).app Z).hom
      x = 0
  rw [← map_nsmul
    ((NatTrans.rightDerived (colimit.ι (RightDerivedColimit.underlying Phi) 0) 1).app Z).hom
      3 x, hx, map_zero]

example :
    (∀ n : ℕ, ¬ Nonempty (IsTerminal n)) ∧
    (∀ n : ℕ, (Phi.map (homOfLE (Nat.le_succ n))).hom = (2 : ℤ) • 𝟙 F) ∧
    extClass ≠ 0 ∧ (3 : ℕ) • extClass = 0 ∧
    stageClass 0 ≠ 0 ∧ (3 : ℕ) • stageClass 0 = 0 ∧
    stageClass 1 ≠ stageClass 0 ∧
    (RightDerivedColimit.comparison Phi 1).hom.app Z (stageClass 0) = diagramClass 0 ∧
    (RightDerivedColimit.comparison Phi 1).hom.app Z (stageClass 1) = diagramClass 1 :=
  ⟨no_terminal_vertex, Phi_transition, extClass_ne_zero, extClass_three,
    stage_zero_ne_zero, stage_zero_three, stage_one_ne_zero_stage,
    comparison_stage 0, comparison_stage 1⟩

end RightDerivedPositiveFilteredColimitTests

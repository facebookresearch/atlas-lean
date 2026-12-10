/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFunctorComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMittagLefflerLimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Tactic

/-!
# Integer differences, universe lift and stabilized projection ranges

Universe lift transports the integer tower with transitions multiplication by two. Both
paths through its product comparison send the constant vector three to coordinate minus
three. Its lim¹ comparison is invertible because the actual functor preserves the product
and cokernel. A separate tower with zero first transition and identity tail has every integer
in the eventual range at stage one, but only zero at stage zero. Its actual limit projects
surjectively to stage one and fails to project surjectively to stage zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.SequentialFunctorRangeInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev N : C := ModuleCat.of ℤ ℤ
private abbrev F : C ⥤ D := ModuleCat.uliftFunctor.{1, 0, 0} ℤ
private instance : HasLimits D := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
private instance : HasLimitsOfSize.{0, 0} D := ModuleCat.hasLimitsOfSize.{0, 0, 1, 0}

private def scale (c : ℤ) : N ⟶ N := ModuleCat.ofHom (c • LinearMap.id)
private abbrev A : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ => N) (fun _ => scale 2)
private def vector : N ⟶ sequentialProduct A := Pi.lift (fun _ => scale 3)
private def π (n : ℕ) : sequentialProduct A ⟶ N := Pi.π (fun n : ℕ => A.obj (op n)) n
private def κ : F.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ F) :=
  piComparison F (fun n : ℕ => A.obj (op n))
private def πF (n : ℕ) : sequentialProduct (A ⋙ F) ⟶ F.obj N :=
  Pi.π (fun n : ℕ => F.obj (A.obj (op n))) n

private theorem vector_projection (n : ℕ) : vector ≫ π n = scale 3 := Pi.lift_comp_π _ n

private theorem source_difference : vector ≫ sequentialDifference A ≫ π 0 = scale (-3) := by
  have hd : sequentialDifference A ≫ π 0 = π 0 - π 1 ≫ scale 2 :=
    sequentialDifference_π A 0
  have h : vector ≫ sequentialDifference A ≫ π 0 = scale 3 - scale 3 ≫ scale 2 := by
    calc
      _ = vector ≫ (π 0 - π 1 ≫ scale 2) :=
        congrArg (fun f : sequentialProduct A ⟶ N => vector ≫ f) hd
      _ = vector ≫ π 0 - vector ≫ (π 1 ≫ scale 2) := Preadditive.comp_sub _ _ _
      _ = vector ≫ π 0 - (vector ≫ π 1) ≫ scale 2 :=
        congrArg (fun f : N ⟶ N => vector ≫ π 0 - f) (Category.assoc _ _ _).symm
      _ = scale 3 - scale 3 ≫ scale 2 :=
        congrArg₂ (fun f g : N ⟶ N => f - g) (vector_projection 0)
          (congrArg (fun f : N ⟶ N => f ≫ scale 2) (vector_projection 1))
  apply h.trans
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℤ) * x - 2 * (3 * x) = -3 * x
  ring

private def leftPath : F.obj N ⟶ F.obj N :=
  F.map vector ≫ F.map (sequentialDifference A) ≫ κ ≫ πF 0
private def rightPath : F.obj N ⟶ F.obj N :=
  F.map vector ≫ κ ≫ sequentialDifference (A ⋙ F) ≫ πF 0

private theorem paths_equal : leftPath = rightPath := by
  have h := congrArg (fun f : F.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ F) =>
    F.map vector ≫ f ≫ πF 0) (sequentialDifference_piComparison F A)
  simpa only [leftPath, rightPath, κ, Category.assoc] using h

private theorem left_value : leftPath.hom (ULift.up (1 : ℤ)) =
    (ULift.up (-3 : ℤ) : F.obj N) := by
  have hp : κ ≫ πF 0 = F.map (π 0) :=
    piComparison_comp_π F (fun n : ℕ => A.obj (op n)) 0
  have hd : F.map (sequentialDifference A) ≫ κ ≫ πF 0 =
      F.map (sequentialDifference A ≫ π 0) :=
    (congrArg (fun f : F.obj (sequentialProduct A) ⟶ F.obj N =>
      F.map (sequentialDifference A) ≫ f) hp).trans
        (F.map_comp (sequentialDifference A) (π 0)).symm
  have hm : leftPath = F.map (scale (-3)) :=
    (congrArg (fun f : F.obj (sequentialProduct A) ⟶ F.obj N => F.map vector ≫ f) hd).trans
      ((F.map_comp vector (sequentialDifference A ≫ π 0)).symm.trans
        (congrArg F.map source_difference))
  have h := congrArg (fun f : F.obj N ⟶ F.obj N => f.hom (ULift.up (1 : ℤ))) hm
  refine h.trans ?_
  change (ULift.up ((-3 : ℤ) * 1) : F.obj N) = ULift.up (-3 : ℤ)
  norm_num

example : (leftPath.hom (ULift.up (1 : ℤ))).down = (-3 : ℤ) :=
  congrArg ULift.down left_value

example : (rightPath.hom (ULift.up (1 : ℤ))).down = (-3 : ℤ) := by
  exact (congrArg (fun f : F.obj N ⟶ F.obj N => (f.hom (ULift.up (1 : ℤ))).down)
    paths_equal.symm).trans (congrArg ULift.down left_value)

example : IsIso (sequentialLimOneComparison F A) := inferInstance

private def transition (n : ℕ) : N ⟶ N := if n = 0 then 0 else 𝟙 N
private abbrev B : ℕᵒᵖ ⥤ C := Functor.ofOpSequence (X := fun _ => N) transition
private abbrev U : ℕᵒᵖ ⥤ Type := B ⋙ forget C

private theorem tail_transition (n : ℕ) (hn : 1 ≤ n) :
    B.map (homOfLE (Nat.le_succ n)).op = 𝟙 N := by
  have ht : B.map (homOfLE (Nat.le_succ n)).op = transition n :=
    Functor.ofOpSequence_map_homOfLE_succ (C := C) (X := fun _ => N) transition n
  have h : n ≠ 0 := by omega
  exact ht.trans (by simp [transition, h]; rfl)

private theorem tail_surjective (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (U.map (homOfLE (Nat.le_succ n)).op) := by
  intro x
  refine ⟨x, ?_⟩
  change (B.map (homOfLE (Nat.le_succ n)).op).hom x = x
  exact congrArg (fun f : N ⟶ N => f.hom x) (tail_transition n hn)

private theorem mittag_leffler : U.IsMittagLeffler :=
  U.isMittagLeffler_of_eventually_surjective_transition ⟨1, tail_surjective⟩

private theorem stage_one_eventual (x : ℤ) : x ∈ U.eventualRange (op 1) := by
  apply (U.mem_eventualRange_iff).mpr
  intro j f
  have h : 1 ≤ j.unop := leOfHom f.unop
  have hf : f = (homOfLE h).op := Subsingleton.elim _ _
  rw [hf]
  exact U.surjective_map_of_eventually_surjective_transition tail_surjective
    (show 1 ≤ 1 by omega) h x

example : ∃ s : U.sections, s.val (op 1) = (7 : ℤ) :=
  U.exists_section_of_mem_eventualRange mittag_leffler (stage_one_eventual 7)

example : Function.Surjective (limit.π B (op 1)) := by
  intro x
  exact (Concrete.range_limit_π_eq_eventualRange_of_isMittagLeffler B mittag_leffler 1).ge
    (stage_one_eventual x)

private theorem first_transition_zero :
    B.map (homOfLE (Nat.le_succ 0)).op = (0 : N ⟶ N) := by
  have ht : B.map (homOfLE (Nat.le_succ 0)).op = transition 0 :=
    Functor.ofOpSequence_map_homOfLE_succ (C := C) (X := fun _ => N) transition 0
  exact ht.trans (by simp [transition]; rfl)

example : (7 : ℤ) ∉ U.eventualRange (op 0) := by
  intro h
  obtain ⟨x, hx⟩ := (U.mem_eventualRange_iff).mp h (homOfLE (Nat.le_succ 0)).op
  change (B.map (homOfLE (Nat.le_succ 0)).op).hom x = (7 : ℤ) at hx
  have hz : (B.map (homOfLE (Nat.le_succ 0)).op).hom x = 0 :=
    congrArg (fun f : N ⟶ N => f.hom x) first_transition_zero
  have : (0 : ℤ) = 7 := hz.symm.trans hx
  norm_num at this

example : ¬ Function.Surjective (limit.π B (op 0)) := by
  intro h
  obtain ⟨x, hx⟩ := h (7 : ℤ)
  have hw : limit.π B (op 1) ≫ B.map (homOfLE (Nat.le_succ 0)).op = limit.π B (op 0) :=
    limit.w B (homOfLE (Nat.le_succ 0)).op
  have hz : limit.π B (op 0) = (0 : limit B ⟶ N) :=
    hw.symm.trans ((congrArg (fun f : N ⟶ N => limit.π B (op 1) ≫ f)
      first_transition_zero).trans comp_zero)
  have hx0 : (limit.π B (op 0)).hom x = (0 : ℤ) :=
    congrArg (fun f : limit B ⟶ N => f.hom x) hz
  have : (0 : ℤ) = 7 := hx0.symm.trans hx
  norm_num at this

end MathlibExtTest.SequentialFunctorRangeInteger

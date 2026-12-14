/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialPrimitiveDescent

/-!
# Vanishing of the actual descended primitive-choice obstruction

Exactness of identity-minus-shift followed by its cokernel gives one epimorphic
refinement on which the discrepancy is a difference of cycles. Subtracting
those cycles produces a compatible primitive family. Conversely any compatible
family on an epimorphic cover makes the same original-base obstruction zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex.SequentialPrimitiveCriterion

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) {U W : C}
    (X : (Functor.const ℕᵒᵖ).obj U ⟶ T ⋙ cyclesFunctor C (.up ℤ) (n + 1))
    (q : W ⟶ U) [Epi q] (y : ∀ m : ℕ, W ⟶ (T.obj (op m)).X n)
    (hy : ∀ m, y m ≫ (T.obj (op m)).d n (n + 1) =
      q ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1))

private theorem exists_difference_refinement {Z : ℕᵒᵖ ⥤ C}
    (d : W ⟶ sequentialProduct Z) (hd : d ≫ sequentialLimOneπ Z = 0) :
    ∃ (V : C) (r : V ⟶ W) (c : V ⟶ sequentialProduct Z),
      Epi r ∧ c ≫ sequentialDifference Z = r ≫ d := by
  let b := kernel.lift (sequentialLimOneπ Z) (sequentialDifference Z)
    (sequentialDifference_comp_limOneπ Z)
  haveI : Epi b := (sequentialDifference_limOne_exact Z).epi_kernelLift
  let a := kernel.lift (sequentialLimOneπ Z) d hd
  let V := pullback b a
  let r := pullback.snd b a
  let c := pullback.fst b a
  haveI : Epi r := by dsimp [r]; infer_instance
  refine ⟨V, r, c, inferInstance, ?_⟩
  have h : c ≫ b = r ≫ a := pullback.condition
  simpa only [a, b, Category.assoc, kernel.lift_ι] using
    congrArg (fun k => k ≫ kernel.ι (sequentialLimOneπ Z)) h

/-- Zero obstruction produces actual compatible primitives on an epi refinement. -/
theorem exists_refinement_compatible_of_obstruction_zero
    (hzero : SequentialPrimitiveDescent.obstruction T n X q y hy = 0) :
    ∃ (V : C) (r : V ⟶ W) (y' : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n),
      Epi r ∧
        (∀ m, y' m ≫ (T.obj (op m)).d n (n + 1) =
          (r ≫ q) ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) ∧
        (∀ m, y' (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y' m) := by
  let Z := SequentialPrimitiveDefect.cycleTower T n
  let d := SequentialPrimitiveDefect.product T n X q y hy
  have hd : d ≫ sequentialLimOneπ Z = 0 := by
    change SequentialPrimitiveDefect.obstruction T n X q y hy = 0
    rw [← SequentialPrimitiveDescent.projection_obstruction, hzero, comp_zero]
  obtain ⟨V, r, c, hr, hdiff⟩ := exists_difference_refinement d hd
  haveI : Epi r := hr
  let q' := r ≫ q
  let y' (m : ℕ) := r ≫ y m - c ≫ Pi.π (fun m => (T.obj (op m)).cycles n) m ≫
    (T.obj (op m)).iCycles n
  have hy' (m : ℕ) : y' m ≫ (T.obj (op m)).d n (n + 1) =
      q' ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1) := by
    simp only [y', q', Preadditive.sub_comp, Category.assoc, hy,
      HomologicalComplex.iCycles_d, comp_zero, sub_zero]
  have hcoord (m : ℕ) :
      c ≫ Pi.π (fun m => (T.obj (op m)).cycles n) m ≫ (T.obj (op m)).iCycles n -
        c ≫ Pi.π (fun m => (T.obj (op m)).cycles n) (m + 1) ≫
          (T.obj (op (m + 1))).iCycles n ≫ (SequentialPrimitiveDefect.transition T m).f n =
      r ≫ y m - r ≫ y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n := by
    have h := congrArg
      (fun k => k ≫ Pi.π (fun m => (T.obj (op m)).cycles n) m ≫ (T.obj (op m)).iCycles n)
      hdiff
    simpa only [Z, d, Category.assoc, sequentialDifference_π_assoc,
      Preadditive.comp_sub, Preadditive.sub_comp,
      SequentialPrimitiveDefect.product_π_assoc, SequentialPrimitiveDefect.cycle_iCycles,
      SequentialPrimitiveDefect.term, SequentialPrimitiveDefect.cycleTower,
      Functor.comp_map, cyclesFunctor_map, HomologicalComplex.cyclesMap_i,
      SequentialPrimitiveDefect.transition] using h
  have hc (m : ℕ) : y' (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y' m := by
    simp only [y', Preadditive.sub_comp, Category.assoc]
    apply sub_eq_zero.mp
    calc
      _ = (c ≫ Pi.π (fun m => (T.obj (op m)).cycles n) m ≫ (T.obj (op m)).iCycles n -
          c ≫ Pi.π (fun m => (T.obj (op m)).cycles n) (m + 1) ≫
            (T.obj (op (m + 1))).iCycles n ≫ (SequentialPrimitiveDefect.transition T m).f n) -
          (r ≫ y m - r ≫ y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n) := by abel
      _ = 0 := by rw [hcoord, sub_self]
  exact ⟨V, r, y', inferInstance, hy', hc⟩

/-- The refined cover retains the original base and all compatible primitive equations. -/
theorem exists_compatible_of_obstruction_zero
    (hzero : SequentialPrimitiveDescent.obstruction T n X q y hy = 0) :
    ∃ (V : C) (q' : V ⟶ U) (y' : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n),
      Epi q' ∧
        (∀ m, y' m ≫ (T.obj (op m)).d n (n + 1) =
          q' ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) ∧
        (∀ m, y' (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y' m) := by
  obtain ⟨V, r, y', hr, hy', hc⟩ :=
    exists_refinement_compatible_of_obstruction_zero T n X q y hy hzero
  haveI : Epi r := hr
  exact ⟨V, r ≫ q, y', inferInstance, hy', hc⟩

/-- The descended original-base class vanishes iff one compatible primitive family exists. -/
theorem obstruction_zero_iff_compatible :
    SequentialPrimitiveDescent.obstruction T n X q y hy = 0 ↔
      ∃ (V : C) (q' : V ⟶ U) (y' : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n),
        Epi q' ∧
          (∀ m, y' m ≫ (T.obj (op m)).d n (n + 1) =
            q' ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) ∧
          (∀ m, y' (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y' m) := by
  constructor
  · exact exists_compatible_of_obstruction_zero T n X q y hy
  · rintro ⟨V, q', y', hq', hy', hc⟩
    haveI : Epi q' := hq'
    have heq := SequentialPrimitiveDescent.obstruction_eq_of_covers T n X q y hy q' y' hy'
    exact heq.symm.trans
      (SequentialPrimitiveDescent.obstruction_eq_zero_of_compatible T n X q' y' hy' hc)

section Canonical

variable [HasExactLimitsOfShape (Discrete ℕ) C]
    (hX : ∀ m : ℕ, X.app (op m) ≫ (T.obj (op m)).homologyπ (n + 1) = 0)

/-- The actual countable common cover gives a canonical obstruction on the original base. -/
def canonicalObstruction : U ⟶ sequentialLimOne (SequentialPrimitiveDefect.cycleTower T n) :=
  SequentialPrimitiveDescent.obstruction T n X
    (SequentialCommonPrimitives.projection T n X hX)
    (SequentialCommonPrimitives.primitive T n X hX)
    (SequentialCommonPrimitives.primitive_projection T n X hX)

/-- No compatible-choice or ML assumption is used in this canonical criterion. -/
theorem canonicalObstruction_zero_iff_compatible :
    canonicalObstruction T n X hX = 0 ↔
      ∃ (V : C) (q' : V ⟶ U) (y' : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n),
        Epi q' ∧
          (∀ m, y' m ≫ (T.obj (op m)).d n (n + 1) =
            q' ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) ∧
          (∀ m, y' (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y' m) :=
  obstruction_zero_iff_compatible T n X
    (SequentialCommonPrimitives.projection T n X hX)
    (SequentialCommonPrimitives.primitive T n X hX)
    (SequentialCommonPrimitives.primitive_projection T n X hX)

end Canonical

end HomologicalComplex.SequentialPrimitiveCriterion

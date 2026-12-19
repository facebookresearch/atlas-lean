/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialCommonPrimitives

/-!
# Descent of the native finite-primitive discrepancy

On the kernel of the original epimorphic cover, all primitives become cycles,
so their discrepancy is an identity-minus-shift boundary. The actual cokernel
of that kernel descends the Roos class to the original base. Choice changes
and epimorphic refinements preserve this descended map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex.SequentialPrimitiveDescent

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) {U W V : C}
    (X : (Functor.const ℕᵒᵖ).obj U ⟶ T ⋙ cyclesFunctor C (.up ℤ) (n + 1))
    (q : W ⟶ U) [Epi q] (y : ∀ m : ℕ, W ⟶ (T.obj (op m)).X n)
    (hy : ∀ m, y m ≫ (T.obj (op m)).d n (n + 1) =
      q ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1))

/-- The obstruction vanishes on the ACTUAL cover kernel. -/
theorem kernel_obstruction : kernel.ι q ≫ SequentialPrimitiveDefect.obstruction T n X q y hy = 0 := by
  let k := kernel.ι q
  have hp := SequentialPrimitiveDefect.obstruction_precomp T n X q y hy k
  have hz := SequentialPrimitiveDefect.obstruction_eq_zero_of_projection_zero T n X
    (k ≫ q) (fun m => k ≫ y m)
    (fun m => by simpa only [Category.assoc] using congrArg (fun t => k ≫ t) (hy m))
    (kernel.condition q)
  exact hp.symm.trans hz

/-- The original base carries the native descended cycle-Roos obstruction. -/
def obstruction : U ⟶ sequentialLimOne (SequentialPrimitiveDefect.cycleTower T n) :=
  (CokernelCofork.IsColimit.desc'
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel q))
    (SequentialPrimitiveDefect.obstruction T n X q y hy)
    (kernel_obstruction T n X q y hy)).val

@[reassoc]
theorem projection_obstruction : q ≫ obstruction T n X q y hy =
    SequentialPrimitiveDefect.obstruction T n X q y hy :=
  (CokernelCofork.IsColimit.desc'
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel q))
    (SequentialPrimitiveDefect.obstruction T n X q y hy)
    (kernel_obstruction T n X q y hy)).property

/-- The descended map is independent of the finite choices on a fixed cover. -/
theorem obstruction_eq (y' : ∀ m : ℕ, W ⟶ (T.obj (op m)).X n)
    (hy' : ∀ m, y' m ≫ (T.obj (op m)).d n (n + 1) =
      q ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) :
    obstruction T n X q y' hy' = obstruction T n X q y hy := by
  apply (cancel_epi q).1
  rw [projection_obstruction, projection_obstruction]
  exact SequentialPrimitiveDefect.obstruction_eq T n X q y hy y' hy'

/-- Epimorphic refinement does not change the original-base obstruction. -/
theorem obstruction_eq_of_refinement (f : V ⟶ W) [Epi f] :
    obstruction T n X (f ≫ q) (fun m => f ≫ y m)
        (fun m => by simpa only [Category.assoc] using congrArg (fun t => f ≫ t) (hy m)) =
      obstruction T n X q y hy := by
  apply (cancel_epi (f ≫ q)).1
  calc
    _ = SequentialPrimitiveDefect.obstruction T n X (f ≫ q) (fun m => f ≫ y m)
        (fun m => by simpa only [Category.assoc] using congrArg (fun t => f ≫ t) (hy m)) :=
      projection_obstruction T n X (f ≫ q) (fun m => f ≫ y m) _
    _ = f ≫ SequentialPrimitiveDefect.obstruction T n X q y hy :=
      SequentialPrimitiveDefect.obstruction_precomp T n X q y hy f
    _ = f ≫ (q ≫ obstruction T n X q y hy) :=
      congrArg (fun t => f ≫ t) (projection_obstruction T n X q y hy).symm
    _ = _ := (Category.assoc _ _ _).symm

/-- Compatible choices make the descended obstruction zero. -/
theorem obstruction_eq_zero_of_compatible
    (hc : ∀ m, y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y m) :
    obstruction T n X q y hy = 0 := by
  apply (cancel_epi q).1
  rw [projection_obstruction, comp_zero]
  exact SequentialPrimitiveDefect.obstruction_eq_zero_of_compatible T n X q y hy hc

/-- Two original epimorphic covers give the SAME descended map. -/
theorem obstruction_eq_of_covers (q' : V ⟶ U) [Epi q']
    (y' : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n)
    (hy' : ∀ m, y' m ≫ (T.obj (op m)).d n (n + 1) =
      q' ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) :
    obstruction T n X q' y' hy' = obstruction T n X q y hy := by
  let f := pullback.fst q q'
  let g := pullback.snd q q'
  haveI : Epi f := by dsimp [f]; infer_instance
  haveI : Epi g := by dsimp [g]; infer_instance
  have hq : f ≫ q = g ≫ q' := pullback.condition
  have hfy : ∀ m, (f ≫ y m) ≫ (T.obj (op m)).d n (n + 1) =
      (f ≫ q) ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1) := by
    intro m
    simpa only [Category.assoc] using congrArg (fun t => f ≫ t) (hy m)
  have hgy : ∀ m, (g ≫ y' m) ≫ (T.obj (op m)).d n (n + 1) =
      (f ≫ q) ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1) := by
    intro m
    calc
      _ = (g ≫ q') ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1) := by
        simpa only [Category.assoc] using congrArg (fun t => g ≫ t) (hy' m)
      _ = _ := congrArg
        (fun t => t ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) hq.symm
  have heq := SequentialPrimitiveDefect.obstruction_eq T n X (f ≫ q)
    (fun m => f ≫ y m) hfy (fun m => g ≫ y' m) hgy
  apply (cancel_epi (f ≫ q)).1
  calc
    _ = g ≫ SequentialPrimitiveDefect.obstruction T n X q' y' hy' := by
      rw [hq, Category.assoc, projection_obstruction]
    _ = SequentialPrimitiveDefect.obstruction T n X (f ≫ q)
        (fun m => g ≫ y' m) hgy := by
      have h := SequentialPrimitiveDefect.obstruction_precomp T n X q' y' hy' g
      simpa only [hq] using h.symm
    _ = SequentialPrimitiveDefect.obstruction T n X (f ≫ q)
        (fun m => f ≫ y m) hfy := heq
    _ = _ := by
      rw [Category.assoc, projection_obstruction]
      exact SequentialPrimitiveDefect.obstruction_precomp T n X q y hy f

end HomologicalComplex.SequentialPrimitiveDescent

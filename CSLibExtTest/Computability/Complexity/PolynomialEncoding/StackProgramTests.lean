/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgram
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgramHost
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnaryLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackStateFrameMap

open Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding StackWords StackProgram.Code.Partial

private def popInput (k : Fin 3) : List Bool := if k = 0 then [true] else [false]
private def popOutput : Store (Fin 3) := update popInput 0 []

example : Works (bind (pure true) (fun b => pushWord (2 : Fin 3) [b])) 2 popInput
    (some ((), update popInput 2 [true, false])) :=
  bind_some (q := fun b => pushWord 2 [b]) (pure_run true popInput) (pushWord_run 2 [true] popInput)

example : Works (bind (fail (α := Bool)) (fun b => pushWord (2 : Fin 3) [b])) 1
    popInput none := bind_none (fail_run popInput)

private noncomputable def popStep : Program (Fin 3) Bool :=
  bind (pop 0) (fun b => pure b.isSome)

private theorem popStep_run (S : Store (Fin 3)) :
    Works popStep 2 S (some ((S 0).head?.isSome, update S 0 (S 0).tail)) :=
  bind_some (q := fun (b : Option Bool) => pure b.isSome) (pop_run 0 S)
    (pure_run (S 0).head?.isSome (update S 0 (S 0).tail))

example : Works (iterate popStep) 4 popInput (some ((), popOutput)) := by
  have h₁ : Works popStep 2 popInput (some (true, popOutput)) := popStep_run popInput
  have h₂ : Works popStep 2 popOutput (some (false, popOutput)) := by
    simpa [popOutput] using popStep_run popOutput
  exact (LoopTrace.more h₁ (LoopTrace.stop h₂)).run

example : MetaMathlibExt.ComplexityTheory.IsPolyTime (fun x : List Bool => x) := by
  refine StackProgram.isPolyTime_of_runs
    (StackProgram.Code.pure () : StackProgram.Code (fun _ : Fin 1 => Bool) Unit)
    (List.finRange 1) (List.nodup_finRange _) List.mem_finRange 0 0 (Polynomial.C 1) id ?_
  intro x
  rw [Polynomial.eval_C]
  let S : Store (Fin 1) := update (fun _ => []) 0 x
  exact (StackProgram.Code.pure_run (a := ()) (Γ := fun _ : Fin 1 => Bool) S).weaken
    le_rfl (by rintro _ _ ⟨_, rfl⟩; rfl)

private def loopInput (k : Fin 3) : List Bool := if k = 0 then [true, true] else []

example : (forUnary (0 : Fin 3) 1 (pushWord 2 [false])).Runs 8 loopInput
    (fun result T => result = some () ∧ T 0 = [true, true] ∧ T 1 = [] ∧
      T 2 = [false, false]) := by
  refine forUnary_run 0 1 (by decide) (pushWord 2 [false]) 2 1
    (fun i T => T 2 = List.replicate i false) ?_ ?_ loopInput rfl rfl rfl
  · intro _ _ _ h ha
    exact (h 2 (by decide) (by decide)).trans ha
  · intro i _ S _ _ hi
    refine ⟨_, pushWord_run 2 [false] S, ?_, ?_, ?_⟩
    · exact update_of_ne (by decide : (0 : Fin 3) ≠ 2) _ _
    · exact update_of_ne (by decide : (1 : Fin 3) ≠ 2) _ _
    · simp [hi, List.replicate_succ]

private def frames : List (List Bool) := [[], [true]]

private theorem frames_short (w : List Bool) (hw : w ∈ frames) : w.length ≤ 1 := by
  simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> decide

private def mapInput (k : Fin 4) : List Bool :=
  if k = 0 then frames.flatMap delimit else if k = 3 then [false] else []

example : ∃ T, Works (mapFrames (Embedding.refl (Fin 4)) (pure ())) 36 mapInput
    (some ((), T)) ∧ T 0 = [] ∧ T 3 = [true, false] := by
  have hbody (w : List Bool) (_ : w ∈ frames) (S : Store (Fin 4)) (_ : True) (hw : S 1 = w) :
      Works (pure ()) 1 S (some ((), update S 1 w)) := by
    rw [← hw, update_eq_self]
    exact pure_run () S
  obtain ⟨T, hr, hin, _, _, hout, _⟩ :=
    mapFrames_run (Embedding.refl (Fin 4)) (pure ()) id (fun _ => True)
      (fun _ _ _ _ => trivial) 1 4 1 frames hbody frames_short mapInput trivial rfl (by decide)
      rfl rfl
  exact ⟨T, hr, hin, hout⟩

private def layout : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)

private theorem state_not_local : (4 : Fin 5) ∉ Set.range layout := by
  rintro ⟨i, hi⟩
  have hv : i.val = 4 := congrArg Fin.val hi
  exact i.isLt.ne hv

private def stateInput (k : Fin 5) : List Bool :=
  if k = 0 then frames.flatMap delimit else if k = 3 then [false]
  else if k = 4 then [true] else []

private theorem state_push (a : ℕ) (w : List Bool) (T : Store (Fin 5))
    (hw : T (layout 1) = w) (ha : T 4 = List.replicate a true) :
    Works (pushWord 4 [true]) 1 T
      (some ((), setTwo T (layout 1) 4 w (List.replicate (a + 1) true))) := by
  rw [← hw, setTwo, update_eq_self]
  simpa [ha, List.replicate_succ] using pushWord_run 4 [true] T

example : ∃ T, Works (mapFrames layout (pushWord 4 [true])) 36 stateInput
    (some ((), T)) ∧ T 3 = [true, false] ∧ T 4 = [true, true, true] := by
  obtain ⟨T, hr, _, _, _, hout, hstate, _⟩ :=
    mapFrames_state_run layout 4 state_not_local (pushWord 4 [true])
      (fun a : ℕ => List.replicate a true) (fun a _ => a + 1) (fun _ w => w)
      (fun _ rows => ∀ w ∈ rows, w.length ≤ 1) (fun _ => True)
      (fun _ _ _ _ => trivial) (fun _ _ _ h w hw => h w (List.mem_cons_of_mem _ hw)) 1 4 1
      (fun a w _ T _ _ h1 h4 => state_push a w T h1 h4)
      (fun _ _ _ h => h _ (by simp)) frames 1 stateInput frames_short trivial rfl rfl (by decide)
      rfl rfl
  exact ⟨T, hr, hout, hstate⟩

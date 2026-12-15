/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# Prepending a copy of a framed word

Copy one raw payload and prepend its canonical frame to a destination list. This updates the
encountered-name list while leaving the current query available for other lookups. No step has
to traverse the already accumulated list.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Append at the head of the framed list: slots 0 and 1 are source and destination. -/
noncomputable def prependFramedCopy (l : Fin 5 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 2) (l 3)) fun _ =>
    bind (frame (l 2) (l 4)) (fun _ => move (l 4) (l 1))

/-- The stored destination is exactly one frame longer, with all scratch restored. The bound
is linear in the source word size and independent of the old destination size. -/
theorem prependFramedCopy_run (l : Fin 5 ↪ K) (S : Store K)
    (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) (h₄ : S (l 4) = []) :
    Works (prependFramedCopy l) (5 * (S (l 0)).length + 5) S
      (some ((), update S (l 1) (delimit (S (l 0)) ++ S (l 1)))) := by
  let x := S (l 0)
  let w := delimit x
  let T := update S (l 2) x
  let U := update S (l 4) w.reverse
  have ne {i j : Fin 5} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := copy_run (l 0) (l 2) (l 3) (ne (by decide)) (ne (by decide)) (ne (by decide)) S h₃
  rw [h₂, List.append_nil] at hCopy
  have ht₂ : T (l 2) = x := update_self _ _ _
  have ht₄ : T (l 4) = [] := (update_of_ne (ne (by decide)) _ _).trans h₄
  have hFrame := frame_run (l 2) (l 4) (ne (by decide)) T
  have hSet : setTwo T (l 2) (l 4) [] w.reverse = U := by
    simp only [setTwo, T, U, update_idem, ← h₂, update_eq_self]
  change Works (frame (l 2) (l 4)) _ T
    (some ((), setTwo T (l 2) (l 4) [] ((delimit (T (l 2))).reverse ++ T (l 4)))) at hFrame
  rw [ht₂, ht₄, List.append_nil, hSet] at hFrame
  have hu₄ : U (l 4) = w.reverse := update_self _ _ _
  have hu₁ : U (l 1) = S (l 1) := update_of_ne (ne (by decide)) _ _
  have hMove := move_run (l 4) (l 1) (ne (by decide)) U
  have hOut : setTwo U (l 4) (l 1) [] (w ++ S (l 1)) = update S (l 1) (w ++ S (l 1)) := by
    simp only [U, setTwo, update_idem, ← h₄, update_eq_self]
  rw [hu₄, hu₁, List.reverse_reverse, List.length_reverse, hOut] at hMove
  have h := bind_some (q := fun _ => bind (frame (l 2) (l 4)) (fun _ => move (l 4) (l 1)))
    hCopy (bind_some (q := fun _ => move (l 4) (l 1)) hFrame hMove)
  refine h.mono ?_
  have hw : w.length = 2 * (S (l 0)).length + 1 := length_delimit _
  change 2 * (S (l 0)).length + 2 + ((S (l 0)).length + 1 + (w.length + 1)) ≤ _
  omega

/-- Put a framed copy onto a reverse accumulator without consuming the original word. -/
noncomputable def frameReverseCopy (l : Fin 4 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 2) (l 3)) (fun _ => frame (l 2) (l 1))

/-- The reverse frame copy charges reading and framing the complete source word. -/
theorem frameReverseCopy_run (l : Fin 4 ↪ K) (S : Store K) (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) :
    Works (frameReverseCopy l) (3 * (S (l 0)).length + 3) S
      (some ((), update S (l 1) ((delimit (S (l 0))).reverse ++ S (l 1)))) := by
  let x := S (l 0)
  let T := update S (l 2) x
  have ne {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := copy_run (l 0) (l 2) (l 3) (ne (by decide)) (ne (by decide)) (ne (by decide)) S h₃
  rw [h₂, List.append_nil] at hCopy
  have ht₂ : T (l 2) = x := update_self _ _ _
  have ht₁ : T (l 1) = S (l 1) := update_of_ne (ne (by decide)) _ _
  have hFrame := frame_run (l 2) (l 1) (ne (by decide)) T
  rw [ht₂, ht₁] at hFrame
  have hS : setTwo T (l 2) (l 1) [] ((delimit x).reverse ++ S (l 1)) =
      update S (l 1) ((delimit x).reverse ++ S (l 1)) := by
    simp only [setTwo, T, update_idem, ← h₂, update_eq_self]
  rw [hS] at hFrame
  have hw := bind_some (q := fun _ => frame (l 2) (l 1)) hCopy hFrame
  exact hw.mono (by dsimp only [x]; omega)

end Cslib.Complexity.PolynomialEncoding.StackWords

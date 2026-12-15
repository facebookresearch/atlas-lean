/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# Moving two words into one ordered frame sequence

Consume two source words, frame both into one reverse accumulator and move the result to its
forward destination. This serializes two unary endpoint labels without losing field boundaries.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- The fields at 0 and 1 are consumed, and the forward frame sequence is prepended at 3. -/
noncomputable def transferFramedPair (l : Fin 4 ↪ K) : Program K Unit :=
  bind (frame (l 0) (l 2)) fun _ => bind (frame (l 1) (l 2)) fun _ => move (l 2) (l 3)

/-- The machine writes one frame for each input, in order, and restores the scratch. -/
theorem transferFramedPair_run (l : Fin 4 ↪ K) (S : Store K) (he : S (l 2) = []) :
    Works (transferFramedPair l) (3 * ((S (l 0)).length + (S (l 1)).length) + 5) S
      (some ((), update (setTwo S (l 0) (l 1) [] []) (l 3)
        (delimit (S (l 0)) ++ delimit (S (l 1)) ++ S (l 3)))) := by
  let a := S (l 0)
  let b := S (l 1)
  let u := delimit a
  let v := delimit b
  let T := setTwo S (l 0) (l 2) [] u.reverse
  let U := setTwo T (l 1) (l 2) [] (v.reverse ++ u.reverse)
  have ne {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hA := frame_run (l 0) (l 2) (ne (by decide)) S
  rw [he, List.append_nil] at hA
  have ht₁ : T (l 1) = b := by simp [T, b, setTwo]
  have ht₂ : T (l 2) = u.reverse := update_self _ _ _
  have hB := frame_run (l 1) (l 2) (ne (by decide)) T
  rw [ht₁, ht₂] at hB
  have hu₂ : U (l 2) = (u ++ v).reverse := by simp [U, setTwo, List.reverse_append]
  have hu₃ : U (l 3) = S (l 3) := by simp [U, T, setTwo]
  have hM := move_run (l 2) (l 3) (ne (by decide)) U
  rw [hu₂, hu₃, List.reverse_reverse, List.length_reverse] at hM
  have hStore : setTwo U (l 2) (l 3) [] (u ++ v ++ S (l 3)) =
      update (setTwo S (l 0) (l 1) [] []) (l 3) (u ++ v ++ S (l 3)) := by
    funext k
    by_cases h0 : k = l 0
    · subst k; simp [U, T, setTwo]
    by_cases h1 : k = l 1
    · subst k; simp [U, setTwo]
    by_cases h2 : k = l 2
    · subst k; simp [setTwo, he]
    by_cases h3 : k = l 3
    · subst k; simp [setTwo]
    simp only [U, T, setTwo, update_of_ne h0, update_of_ne h1, update_of_ne h2, update_of_ne h3]
  rw [hStore] at hM
  have h := bind_some (q := fun _ => bind (frame (l 1) (l 2)) (fun _ => move (l 2) (l 3)))
    hA (bind_some (q := fun _ => move (l 2) (l 3)) hB hM)
  refine h.mono ?_
  change a.length + 1 + (b.length + 1 + ((u ++ v).length + 1)) ≤ 3 * (a.length + b.length) + 5
  simp only [u, v, List.length_append, length_delimit]
  omega

end Cslib.Complexity.PolynomialEncoding.StackWords

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# Clearing a fixed set of stack registers

A subroutine may have several generated work words to clear on return. The charged time is the
sum of their actual input lengths plus loop exits, and the store result is exact, including when
a register is named twice. All other registers retain their original value.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Clear every stack in a fixed register list. -/
noncomputable def clearWords : List K → Program K Unit
  | [] => pure ()
  | k :: ks => bind (clear k) (fun _ => clearWords ks)

/-- The exact store after clearing the specified registers. -/
def clearWordsStore (rs : List K) (S : Store K) : Store K :=
  fun k => if k ∈ rs then [] else S k

/-- Every clear loop is charged in the length of its input word, plus one exit. -/
def clearWordsBound (rs : List K) (S : Store K) : ℕ :=
  (rs.map fun k => (S k).length + 1).sum + 1

/-- The cleanup's actual bounded run leaves no residue in any work register. -/
theorem clearWords_run (rs : List K) (S : Store K) :
    Works (clearWords rs) (clearWordsBound rs S) S (some ((), clearWordsStore rs S)) := by
  induction rs generalizing S with
  | nil =>
    have h : clearWordsStore [] S = S := by
      funext k
      simp [clearWordsStore]
    simpa only [clearWords, clearWordsBound, List.map_nil, List.sum_nil, Nat.zero_add, h] using
      pure_run () S
  | cons k ks ih =>
    let T := update S k []
    have ht := clear_run k S
    have hRest := ih T
    have hStore : clearWordsStore ks T = clearWordsStore (k :: ks) S := by
      funext x
      by_cases hx : x = k
      · subst x
        simp [clearWordsStore, T]
      · simp [clearWordsStore, T, hx]
    rw [hStore] at hRest
    have hu (x : K) : (T x).length ≤ (S x).length := by
      by_cases hx : x = k
      · subst x; simp [T]
      · rw [show T x = S x from update_of_ne hx _ _]
    have hBound : clearWordsBound ks T ≤ clearWordsBound ks S := by
      have hs (rs : List K) : (rs.map fun k => (T k).length + 1).sum ≤
          (rs.map fun k => (S k).length + 1).sum := by
        induction rs with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (Nat.add_le_add_right (hu r) 1) ih
      exact Nat.add_le_add_right (hs ks) 1
    have h := bind_some (q := fun _ => clearWords ks) ht (hRest.mono hBound)
    refine h.mono ?_
    simp only [clearWordsBound, List.map_cons, List.sum_cons, Nat.add_assoc]
    exact Nat.le_refl _

end Cslib.Complexity.PolynomialEncoding.StackWords

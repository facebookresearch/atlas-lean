/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# Prepend raw words and delimiter frames in reading order

The shared stack instructions push words in reverse order. Reverse the
intermediate word into the destination to prepend it in reading order.
These operations consume their source and leave scratch empty; they do not
inspect or reinterpret the source payload.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

private theorem reverse_into_run (a b tmp : K) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (p : Program K Unit) (S : Store K) (word : List Bool) (B : ℕ) (ht : S tmp = [])
    (hp : Works p B S (some ((), setTwo S a tmp [] word.reverse))) :
    Works (bind p (fun _ => move tmp b)) (B + (word.length + 1)) S
      (some ((), setTwo S a b [] (word ++ S b))) := by
  let T := setTwo S a tmp [] word.reverse
  have hTt : T tmp = word.reverse := by simp only [T, setTwo, update_self]
  have hTb : T b = S b := by
    simp only [T, setTwo, update_of_ne hbt, update_of_ne hab.symm]
  have hs : setTwo T tmp b [] (word ++ S b) = setTwo S a b [] (word ++ S b) := by
    funext k
    by_cases hb : k = b
    · subst k
      simp only [setTwo, update_self]
    by_cases htmp : k = tmp
    · subst k
      simp only [setTwo, update_of_ne hbt.symm, update_self, update_of_ne hat.symm, ht]
    simp only [T, setTwo, update_of_ne hb, update_of_ne htmp]
  have hm := move_run tmp b hbt.symm T
  rw [hTt, hTb, List.reverse_reverse, List.length_reverse, hs] at hm
  exact bind_some (q := fun _ : Unit => move tmp b) hp hm

/-- **Consume a source word and prepend it in reading order.**

Source: derived here. -/
noncomputable def prependWord (a b tmp : K) : Program K Unit :=
  bind (move a tmp) fun _ => move tmp b

/-- **The exact store and linear run bound for prepending a word.**

Source: derived here. -/
theorem prependWord_run (a b tmp : K) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (S : Store K) (ht : S tmp = []) :
    Works (prependWord a b tmp) (2 * (S a).length + 2) S
      (some ((), setTwo S a b [] (S a ++ S b))) := by
  have h := reverse_into_run a b tmp hab hat hbt (move a tmp) S (S a) ((S a).length + 1) ht
    (by simpa only [ht, List.append_nil] using move_run a tmp hat S)
  exact h.mono (by omega)

/-- **Consume a payload and prepend its canonical delimiter frame.**

Source: derived here. -/
noncomputable def prependFrame (a b tmp : K) : Program K Unit :=
  bind (frame a tmp) fun _ => move tmp b

/-- **The exact store and linear run bound for prepending a frame.**

Source: derived here. -/
theorem prependFrame_run (a b tmp : K) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (S : Store K) (ht : S tmp = []) :
    Works (prependFrame a b tmp) (3 * (S a).length + 3) S
      (some ((), setTwo S a b [] (delimit (S a) ++ S b))) := by
  have h := reverse_into_run a b tmp hab hat hbt (frame a tmp) S (delimit (S a))
    ((S a).length + 1) ht (by simpa only [ht, List.append_nil] using frame_run a tmp hat S)
  rw [length_delimit] at h
  exact h.mono (by omega)

/-- **Prepend the canonical pair word for two payloads already on stacks.**

Source: derived here. -/
noncomputable def prependPair (a b dst tmp : K) : Program K Unit :=
  bind (prependWord b dst tmp) fun _ => prependFrame a dst tmp

/-- **A pair word is a framed first payload followed by the second payload.** Both inputs are
consumed and the rest of the destination is retained. The run is linear in the payload lengths.

Source: derived here. -/
theorem prependPair_run (a b dst tmp : K) (hd : Distinct4 a b dst tmp)
    (S : Store K) (ht : S tmp = []) :
    Works (prependPair a b dst tmp) (3 * (S a).length + 2 * (S b).length + 5) S
      (some ((), update (setTwo S a b [] []) dst (delimit (S a) ++ S b ++ S dst))) := by
  let T := setTwo S b dst [] (S b ++ S dst)
  have h₁ := prependWord_run b dst tmp hd.bta hd.btb hd.tatb S ht
  have hTa : T a = S a := by simp only [T, setTwo, update_of_ne hd.ata, update_of_ne hd.ab]
  have hTt : T tmp = [] := by
    simp only [T, setTwo, update_of_ne hd.tatb.symm, update_of_ne hd.btb.symm, ht]
  have hTdst : T dst = S b ++ S dst := by simp only [T, setTwo, update_self]
  have h₂ := prependFrame_run a dst tmp hd.ata hd.atb hd.tatb T hTt
  have he : setTwo T a dst [] (delimit (S a) ++ (S b ++ S dst)) =
      update (setTwo S a b [] []) dst (delimit (S a) ++ S b ++ S dst) := by
    funext k
    by_cases hdst : k = dst
    · subst k
      simp only [setTwo, update_self, List.append_assoc]
    by_cases ha : k = a
    · subst k
      simp only [setTwo, update_of_ne hdst, update_of_ne hd.ab, update_self]
    by_cases hb : k = b
    · subst k
      simp only [T, setTwo, update_of_ne hdst, update_of_ne ha, update_self]
    simp only [T, setTwo, update_of_ne hdst, update_of_ne ha, update_of_ne hb]
  rw [hTa, hTdst, he] at h₂
  have h := bind_some (q := fun _ : Unit => prependFrame a dst tmp) h₁ h₂
  exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords

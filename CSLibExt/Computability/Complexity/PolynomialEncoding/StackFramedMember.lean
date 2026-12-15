/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDistinctFrames

/-!
# Search a framed word table without consuming it

Run the checked first-match search on a copy. Clear the uninspected suffix
of that copy so subsequent queries start with empty scratch.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Test membership in a framed list without consuming the table or needle.** Stacks 0 and 2
hold the table and needle; the other indicated stacks are scratch.

Source: derived here. -/
noncomputable def framedMember (k : Fin 7 ↪ K) : Program K Bool :=
  bind (copy (k 0) (k 1) (k 4)) fun _ =>
    bind (findFrameWord (distinctSearchStacks k)) fun found =>
      bind (clear (k 1)) fun _ => pure found

private theorem search_remainder_length_le (needle : List Bool) (words : List (List Bool))
    (answer : Bool) (rest : List Bool)
    (h : framedWordSearch needle (words.map delimit).flatten = some (answer, rest)) :
    rest.length ≤ (words.map delimit).flatten.length := by
  induction words with
  | nil =>
    rw [framedWordSearch] at h
    obtain rfl : [] = rest := congrArg Prod.snd (Option.some.inj h)
    simp
  | cons w words ih =>
    change framedWordSearch needle (delimit w ++ (words.map delimit).flatten) = _ at h
    have hn : delimit w ++ (words.map delimit).flatten ≠ [] := by cases w <;> simp [delimit]
    rw [framedWordSearch, ite_eq_right hn, undelimit_delimit] at h
    change (if w = needle then some (true, (words.map delimit).flatten)
      else framedWordSearch needle (words.map delimit).flatten) = _ at h
    have hle : (words.map delimit).flatten.length ≤ ((w :: words).map delimit).flatten.length := by
      change (words.map delimit).flatten.length ≤ (delimit w ++ (words.map delimit).flatten).length
      rw [List.length_append]
      omega
    by_cases he : w = needle
    · rw [ite_eq_left he] at h
      have hr : (words.map delimit).flatten = rest := congrArg Prod.snd (Option.some.inj h)
      rw [← hr]
      exact hle
    · rw [ite_eq_right he] at h
      exact (ih h).trans hle

/-- **Actual TM2 runtime of a reusable table query.** On every well-framed table, the answer
is ordinary list membership of the raw needle payload. All of the original store is restored.

Source: derived here. -/
theorem framedMember_run (k : Fin 7 ↪ K) (S : Store K) (words : List (List Bool))
    (hTable : S (k 0) = (words.map delimit).flatten)
    (h1 : S (k 1) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = [])
    (h5 : S (k 5) = []) (h6 : S (k 6) = []) :
    let L := (S (k 0)).length
    let N := (S (k 2)).length
    Works (framedMember k) ((L + 1) * (2 * L + 3 * N + 8) + 3 * L + 4) S
      (some (decide (S (k 2) ∈ words), S)) := by
  let a := k 0
  let b := k 1
  let n := k 2
  let tmp := k 4
  let T := update S b (S a)
  let C := copy a b tmp
  let Q := findFrameWord (distinctSearchStacks k)
  let post (found : Bool) : Program K Bool := bind (clear b) fun _ => pure found
  have ht : T b = S a := update_self _ _ _
  have hu {i : Fin 7} (hi : i ≠ 1) : T (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hn : T n = S n := hu (by decide)
  have hc : Works C (2 * (S a).length + 2) S (some ((), T)) := by
    have h := copy_run a b tmp (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S h4
    simpa only [show S b = [] from h1, List.append_nil] using h
  have hs := framedWordSearch_encode (S n) words
  rw [← show S a = (words.map delimit).flatten from hTable] at hs
  obtain ⟨⟨answer, rest⟩, he, hr⟩ := Option.map_eq_some_iff.mp hs
  have hanswer : answer = decide (S n ∈ words) := hr
  let B := ((S a).length + 1) * (2 * (S a).length + 3 * (S n).length + 8)
  let U := update T b rest
  have hQ := findFrameWord_run (distinctSearchStacks k) T ((hu (by decide)).trans h3)
    ((hu (by decide)).trans h4) ((hu (by decide)).trans h5) ((hu (by decide)).trans h6)
  change Works Q (((T b).length + 1) * (2 * (T b).length + 3 * (T n).length + 8)) T
    ((framedWordSearch (T n) (T b)).map fun (found, tail) => (found, update T b tail)) at hQ
  have hQ' : Works Q B T (some (answer, U)) := by
    simpa only [ht, hn, he, Option.map_some] using hQ
  have hb : U b = rest := update_self _ _ _
  have hz : update U b [] = S := by
    unfold U T
    rw [update_idem, update_idem, ← show S b = [] from h1, update_eq_self]
  have hclear := clear_run b U
  rw [hb, hz] at hclear
  have h := bind_some (q := fun _ : Unit => bind Q post) hc (bind_some (q := post) hQ'
    (bind_some (q := fun _ : Unit => pure answer) hclear (pure_run answer S)))
  have hRest : rest.length ≤ (S a).length := by
    rw [show S a = (words.map delimit).flatten from hTable] at he ⊢
    exact search_remainder_length_le _ _ _ _ he
  rw [hanswer] at h
  change Works (bind C (fun _ => bind Q post)) (B + 3 * (S a).length + 4) S _
  exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords

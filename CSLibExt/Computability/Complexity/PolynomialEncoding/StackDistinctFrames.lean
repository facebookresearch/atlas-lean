/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameSearch
public import Mathlib.Data.List.Nodup

/-!
# Reject a repeated framed word on the stack machine

Take the first framed word and search a copy of the remaining list for it.
If it is absent, discard the first word and continue with the originals.
The search compares raw payloads exactly. In the RF verifier these words
are canonical undirected edge keys, so this checks both orientations.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

private theorem framedWordSearch_absent (needle : List Bool) (words : List (List Bool))
    (h : needle ∉ words) :
    framedWordSearch needle (words.map delimit).flatten = some (false, []) := by
  induction words with
  | nil => rw [framedWordSearch]; rfl
  | cons w ws ih =>
    have hn : w ≠ needle := fun he => h (he ▸ List.mem_cons_self)
    have ht : needle ∉ ws := fun hm => h (List.mem_cons_of_mem _ hm)
    change framedWordSearch needle (delimit w ++ (ws.map delimit).flatten) = _
    have hf : delimit w ++ (ws.map delimit).flatten ≠ [] := by cases w <;> simp [delimit]
    rw [framedWordSearch, ite_eq_right hf, undelimit_delimit]
    change (if w = needle then some (true, (ws.map delimit).flatten)
      else framedWordSearch needle (ws.map delimit).flatten) = _
    rw [ite_eq_right hn]
    exact ih ht

/-- **Use the six noninput stacks for a framed-word search.**

Source: derived here. -/
def distinctSearchStacks (k : Fin 7 ↪ K) : Fin 6 ↪ K where
  toFun i := k i.succ
  inj' := fun _ _ h => Fin.ext (Nat.succ.inj (congrArg (fun v : Fin 7 => v.val) (k.injective h)))

/-- **Compare the next framed word with every later word.**

Source: derived here. -/
noncomputable def distinctFrameStep (k : Fin 7 ↪ K) : Program K Bool :=
  bind (hasWord (k 0)) fun more =>
    if more then
      bind (splitFrame (k 0) (k 2) (k 4)) fun _ =>
        bind (copy (k 0) (k 1) (k 4)) fun _ =>
          bind (findFrameWord (distinctSearchStacks k)) fun duplicate =>
            if duplicate then fail else bind (clear (k 2)) fun _ => pure true
    else pure false

/-- **Check that there are no repeated payloads in a framed list.**

Source: derived here. -/
noncomputable def distinctFrames (k : Fin 7 ↪ K) : Program K Unit :=
  iterate (distinctFrameStep k)

private theorem distinctFrameStep_cons (k : Fin 7 ↪ K) (S : Store K) (w : List Bool)
    (ws : List (List Bool)) (hS : S (k 0) = delimit w ++ (ws.map delimit).flatten)
    (hs : ∀ i : Fin 7, i ≠ 0 → S (k i) = []) (L : ℕ) (hL : (S (k 0)).length ≤ L) :
    Works (distinctFrameStep k) ((L + 1) * (5 * L + 8) + (4 * L + 10)) S
      (if w ∈ ws then none else some (true, update S (k 0) (ws.map delimit).flatten)) := by
  let src := k 0
  let copyDst := k 1
  let needle := k 2
  let tmp := k 4
  let tail := (ws.map delimit).flatten
  let T := setTwo S src needle tail w
  let U := update T copyDst tail
  let V := update U copyDst []
  let Z := update S src tail
  let P := splitFrame src needle tmp
  let Q := copy src copyDst tmp
  let R := findFrameWord (distinctSearchStacks k)
  let quit (duplicate : Bool) : Program K Bool :=
    if duplicate then fail else bind (clear needle) fun _ => pure true
  let start (more : Bool) := if more then
    bind P fun _ => bind Q fun _ => bind R quit
    else pure false
  have h0 : S src ≠ [] := by rw [hS]; cases w <;> simp [delimit]
  have hp : Works (hasWord src) 1 S (some (true, S)) := by
    have h := hasWord_run src S
    cases h' : S src <;> simp_all
  have hneedle : S needle = [] := hs _ (by decide)
  have htmp : S tmp = [] := hs _ (by decide)
  have hP := splitFrame_run src needle tmp (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) S htmp
  rw [show undelimit (S src) = some (w, tail) from by rw [hS, undelimit_delimit]] at hP
  have hP' : Works P ((S src).length + 2) S (some ((), T)) := by
    simpa only [Option.map_some, hneedle, List.append_nil] using hP
  have hTs {i : Fin 7} (h0 : i ≠ 0) (h2 : i ≠ 2) : T (k i) = S (k i) := by
    simp only [T, setTwo, src, needle, update_of_ne (k.injective.ne h0),
      update_of_ne (k.injective.ne h2)]
  have hT0 : T src = tail := by
    have hne : src ≠ needle := k.injective.ne (by decide)
    simp only [T, setTwo, update_of_ne hne, update_self]
  have hT1 : T copyDst = [] := (hTs (by decide) (by decide)).trans (hs _ (by decide))
  have hT2 : T needle = w := by simp only [T, setTwo, update_self]
  have hT4 : T tmp = [] := (hTs (by decide) (by decide)).trans htmp
  have hQ := copy_run src copyDst tmp (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) T hT4
  have hQ' : Works Q (2 * tail.length + 2) T (some ((), U)) := by
    simpa only [hT0, hT1, List.append_nil] using hQ
  have hUs {i : Fin 7} (h1 : i ≠ 1) : U (k i) = T (k i) :=
    update_of_ne (k.injective.ne h1) _ _
  have hu₁ : U copyDst = tail := update_self _ _ _
  have hu₂ : U needle = w := (hUs (by decide)).trans hT2
  have hu (i : Fin 7) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) : U (k i) = [] :=
    (hUs h1).trans ((hTs h0 h2).trans (hs i h0))
  have hR := findFrameWord_run (distinctSearchStacks k) U
    (hu 3 (by decide) (by decide) (by decide)) (hu 4 (by decide) (by decide) (by decide))
    (hu 5 (by decide) (by decide) (by decide)) (hu 6 (by decide) (by decide) (by decide))
  change Works R (((U copyDst).length + 1) *
      (2 * (U copyDst).length + 3 * (U needle).length + 8)) U
    ((framedWordSearch (U needle) (U copyDst)).map fun (b, rest) =>
      (b, update U copyDst rest)) at hR
  rw [hu₁, hu₂] at hR
  let searchCost := (tail.length + 1) * (2 * tail.length + 3 * w.length + 8)
  have hsizes : tail.length ≤ L ∧ w.length ≤ L := by
    have hl : (delimit w ++ tail).length ≤ L := hS ▸ hL
    rw [List.length_append, length_delimit] at hl
    exact ⟨by omega, by omega⟩
  have hsc : searchCost ≤ (L + 1) * (5 * L + 8) :=
    Nat.mul_le_mul (Nat.add_le_add_right hsizes.1 1) (by rcases hsizes with ⟨_, _⟩; omega)
  change Works (bind (hasWord src) start)
    ((L + 1) * (5 * L + 8) + (4 * L + 10)) S _
  by_cases hd : w ∈ ws
  · have hres := framedWordSearch_encode w ws
    rw [decide_eq_true hd] at hres
    obtain ⟨⟨check, rest⟩, he, hg⟩ := Option.map_eq_some_iff.mp hres
    have hc : check = true := hg
    subst check
    have hR' : Works R searchCost U (some (true, update U copyDst rest)) := by
      simpa only [tail, he, Option.map_some] using hR
    have h := bind_some (q := start) hp
      (bind_some (q := fun _ : Unit => bind Q fun _ => bind R quit) hP'
        (bind_some (q := fun _ : Unit => bind R quit) hQ'
          (bind_some (q := quit) hR' (fail_run (update U copyDst rest)))))
    have hb : 1 + ((S src).length + 2 + (2 * tail.length + 2 + (searchCost + 1))) ≤
        (L + 1) * (5 * L + 8) + (4 * L + 10) := by
      change (S src).length ≤ L at hL
      have htail := hsizes.1
      omega
    simpa only [ite_eq_left hd] using h.mono hb
  · have he : framedWordSearch w tail = some (false, []) := framedWordSearch_absent w ws hd
    have hR' : Works R searchCost U (some (false, V)) := by
      simpa only [he, Option.map_some] using hR
    have hV2 : V needle = w := by
      have hn : needle ≠ copyDst := k.injective.ne (by decide)
      simp only [V, update_of_ne hn, hu₂]
    have hV : update V needle [] = Z := by
      funext i
      by_cases h2 : i = needle
      · subst i
        have hn : needle ≠ src := k.injective.ne (by decide)
        simp only [Z, update_self, update_of_ne hn, hneedle]
      by_cases h1 : i = copyDst
      · subst i
        have h12 : copyDst ≠ needle := k.injective.ne (by decide)
        have h10 : copyDst ≠ src := k.injective.ne (by decide)
        simp only [Z, V, update_of_ne h12, update_of_ne h10, update_self,
          show S copyDst = [] from hs _ (by decide)]
      simp only [V, U, T, Z, setTwo, update_of_ne h1, update_of_ne h2]
    have hC := clear_run needle V
    rw [hV2, hV] at hC
    have h := bind_some (q := start) hp
      (bind_some (q := fun _ : Unit => bind Q fun _ => bind R quit) hP'
        (bind_some (q := fun _ : Unit => bind R quit) hQ'
          (bind_some (q := quit) hR'
            (bind_some (q := fun _ : Unit => pure true) hC (pure_run true Z)))))
    have hb : 1 + ((S src).length + 2 + (2 * tail.length + 2 +
        (searchCost + (w.length + 1 + 1)))) ≤
        (L + 1) * (5 * L + 8) + (4 * L + 10) := by
      change (S src).length ≤ L at hL
      obtain ⟨htail, hw⟩ := hsizes
      omega
    simpa only [ite_eq_right hd] using h.mono hb

private theorem distinctFrames_run_aux (k : Fin 7 ↪ K) (S : Store K) (words : List (List Bool))
    (hS : S (k 0) = (words.map delimit).flatten) (hs : ∀ i : Fin 7, i ≠ 0 → S (k i) = [])
    (L : ℕ) (hL : (S (k 0)).length ≤ L) :
    Works (distinctFrames k) ((words.length + 1) * ((L + 1) * (5 * L + 8) + (4 * L + 10))) S
      (if words.Nodup then some ((), update S (k 0) []) else none) := by
  let B := (L + 1) * (5 * L + 8) + (4 * L + 10)
  induction words generalizing S with
  | nil =>
    have he : S (k 0) = [] := hS
    have hpeek : Works (hasWord (k 0)) 1 S (some (false, S)) := by
      simpa [he] using hasWord_run (k 0) S
    let cont (more : Bool) := if more then
      bind (splitFrame (k 0) (k 2) (k 4)) fun _ =>
        bind (copy (k 0) (k 1) (k 4)) fun _ =>
          bind (findFrameWord (distinctSearchStacks k)) fun duplicate =>
            if duplicate then fail else bind (clear (k 2)) fun _ => pure true
      else pure false
    have hstep : Works (distinctFrameStep k) 2 S (some (false, S)) :=
      bind_some (q := cont) hpeek (pure_run false S)
    have hcost : 2 ≤ B := by
      have hle : 4 * L + 10 ≤ B := Nat.le_add_left _ _
      omega
    have hu : update S (k 0) [] = S := by rw [← he, update_eq_self]
    simpa only [distinctFrames, List.length_nil, Nat.zero_add, Nat.one_mul, List.nodup_nil,
      ite_true, hu] using (repeat_stop hstep).mono hcost
  | cons w words ih =>
    let tail := (words.map delimit).flatten
    let T := update S (k 0) tail
    have hr : S (k 0) = delimit w ++ tail := hS
    have hstep := distinctFrameStep_cons k S w words hr hs L hL
    have hsize : tail.length ≤ L := by
      have hlen : (delimit w ++ tail).length ≤ L := hr ▸ hL
      rw [List.length_append] at hlen
      omega
    have hlen : (w :: words).length + 1 = 1 + (words.length + 1) := by
      simp only [List.length_cons]
      omega
    by_cases hmem : w ∈ words
    · have hstep' : Works (distinctFrameStep k) B S none := by
        simpa only [ite_eq_left hmem] using hstep
      have ht : B ≤ ((w :: words).length + 1) * B := calc
        B = 1 * B := (Nat.one_mul B).symm
        _ ≤ ((w :: words).length + 1) * B := Nat.mul_le_mul_right _ (by omega)
      have hnd : ¬(w :: words).Nodup := List.not_nodup_cons_of_mem hmem
      simpa only [distinctFrames, ite_eq_right hnd] using (repeat_fail hstep').mono ht
    · have hstep' : Works (distinctFrameStep k) B S (some (true, T)) := by
        simpa only [ite_eq_right hmem] using hstep
      have hTs : T (k 0) = (words.map delimit).flatten := update_self _ _ _
      have hT (i : Fin 7) (hi : i ≠ 0) : T (k i) = [] :=
        (update_of_ne (k.injective.ne hi) _ _).trans (hs i hi)
      have hrec := ih T hTs hT (by rw [hTs]; exact hsize)
      have hz : update T (k 0) [] = update S (k 0) [] := by simp only [T, update_idem]
      rw [hz] at hrec
      have hrun := repeat_more hstep' hrec
      change Works (distinctFrames k) (B + (words.length + 1) * B) S
        (if words.Nodup then some ((), update S (k 0) []) else none) at hrun
      have hcost : B + (words.length + 1) * B = ((w :: words).length + 1) * B := by
        rw [hlen]
        simpa only [Nat.one_mul] using (Nat.add_mul 1 (words.length + 1) B).symm
      rw [hcost] at hrun
      simpa only [List.nodup_cons, hmem, not_false_eq_true, true_and] using hrun

private theorem framed_list_number_bound (words : List (List Bool)) :
    words.length ≤ (words.map delimit).flatten.length := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

/-- **The actual distinctness scan exactly recognizes a list with no repeated payload.**
The proof charges a quadratic framed search for each word, whose number is bounded by the
raw length. The original raw list and scratch are empty on success.

Source: derived here. -/
theorem distinctFrames_run (k : Fin 7 ↪ K) (S : Store K) (words : List (List Bool))
    (hS : S (k 0) = (words.map delimit).flatten) (hs : ∀ i : Fin 7, i ≠ 0 → S (k i) = []) :
    let L := (S (k 0)).length
    Works (distinctFrames k) ((L + 1) * ((L + 1) * (5 * L + 8) + (4 * L + 10))) S
      (if words.Nodup then some ((), update S (k 0) []) else none) := by
  have h := distinctFrames_run_aux k S words hS hs _ le_rfl
  have hlen := framed_list_number_bound words
  rw [← hS] at hlen
  exact h.mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right hlen 1))

end Cslib.Complexity.PolynomialEncoding.StackWords

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostFormulaNamesMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGroupedWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupRun

/-!
# Constructing the raw occurrence and compact-name tables

Keep the canonical raw name words in two tables. The occurrence table retains repetitions, for
subsequent counts and occurrence ranks. The second table uses the same last-occurrence rule as
`occurringVars`, so its lookup positions are the compact variable labels. Neither table depends
in size on the numerical values of the labels.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Enumerate and deduplicate the raw names of the canonical formula at slot 0.
Slot 11 receives the full occurrence word list and slot 12 receives the compact list. -/
noncomputable def formulaCompactNames (l : Fin 13 ↪ K) : Program K Unit :=
  bind (formulaNameFrames ((Fin.castLEEmb (by decide : 10 ≤ 13)).trans l)) fun _ =>
    bind (move (l 3) (l 11)) fun _ =>
      bind (copy (l 11) (l 0) (l 12)) fun _ =>
        bind (dedupFrames ((Fin.castLEEmb (by decide : 11 ≤ 13)).trans l)) fun _ =>
          move (l 3) (l 12)

private theorem natListWord (xs : List ℕ) : bitEncode xs = (xs.map encodeNat).flatMap delimit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change delimit (encodeNat x) ++ bitEncode xs = (encodeNat x :: xs.map encodeNat).flatMap delimit
    rw [List.flatMap_cons, ih]

-- The occurrence-name word is no longer than its original formula word.
theorem nameWord_length_le (φ : CNF) :
    (bitEncode (formulaNameList φ)).length ≤ (bitEncode φ).length := by
  induction φ with
  | nil => exact le_rfl
  | cons c φ ih =>
    change (bitEncode (c.map Prod.fst ++ formulaNameList φ)).length ≤
      (delimit (bitEncode c) ++ bitEncode φ).length
    have hc := codeNameList_len c
    simp only [natListWord, List.map_append, List.flatMap_append, List.length_append] at hc ih ⊢
    rw [length_delimit]
    omega

-- Removing duplicate framed words cannot increase their bit length.
theorem dedupFrames_length_le (rows : List (List Bool)) :
    (rows.dedup.flatMap delimit).length ≤ (rows.flatMap delimit).length :=
  ((List.dedup_sublist rows).flatMap _).length_le

/-- A polynomial actual TM2 run produces both canonical name tables and restores everything
except the consumed input. Its output agrees exactly with the compact order of the graph proof. -/
theorem formulaCompactNames_run (l : Fin 13 ↪ K) (S : Store K) (φ : CNF) (N : ℕ)
    (hx : S (l 0) = bitEncode φ) (hLen : (S (l 0)).length ≤ N)
    (he : ∀ i : Fin 13, i ≠ 0 → S (l i) = []) :
    Works (formulaCompactNames l)
      ((N + 1) * (2 * N + (N + 1) * (7 * N + 17) + (N + 1) + 6) +
        (N + 1) * (7 * N + 9 + (N + 1) * (5 * N + 12)) + 4 * N + 4) S
      (some ((), setTwo (update S (l 0) []) (l 11) (l 12)
        (bitEncode (formulaNameList φ)) (bitEncode (occurringVars φ)))) := by
  let p := (Fin.castLEEmb (by decide : 10 ≤ 13)).trans l
  let q := (Fin.castLEEmb (by decide : 11 ≤ 13)).trans l
  let words := occurrenceWords φ
  let names := bitEncode (formulaNameList φ)
  let T := setTwo S (l 0) (l 3) [] names.reverse
  let U := update (update S (l 0) []) (l 11) names
  let V := update U (l 0) names
  let W := setTwo V (l 0) (l 3) [] (words.dedup.flatMap delimit).reverse
  have ne {i j : Fin 13} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have low (i : Fin 10) (hi : i ≠ 0) : S (p i) = [] := by
    apply he
    intro h
    exact hi (Fin.ext (congrArg (fun x : Fin 13 => x.val) h))
  have hNames := formulaNameFrames_run p S φ N hx hLen low
  have hw : names = words.flatMap delimit := natListWord _
  have hsmall : names.length ≤ N := (nameWord_length_le φ).trans (congrArg List.length hx ▸ hLen)
  have hT3 : T (l 3) = names.reverse := update_self _ _ _
  have hT11 : T (l 11) = [] := by
    simp [T, setTwo, he 11 (by decide)]
  have hMove := move_run (l 3) (l 11) (ne (by decide)) T
  have h₁ : setTwo T (l 3) (l 11) [] names = U := by
    have ht : update T (l 3) [] = update S (l 0) [] := by
      dsimp only [T, setTwo]
      rw [update_idem]
      have h : (update S (l 0) []) (l 3) = [] := by simp [he 3 (by decide)]
      calc
        _ = update (update S (l 0) []) (l 3) ((update S (l 0) []) (l 3)) := by rw [h]
        _ = _ := update_eq_self _ _
    exact congrArg (fun A => update A (l 11) names) ht
  rw [hT3, hT11, List.reverse_reverse, List.append_nil, List.length_reverse, h₁] at hMove
  have hU11 : U (l 11) = names := update_self _ _ _
  have hU0 : U (l 0) = [] := by simp [U]
  have hU12 : U (l 12) = [] := by simp [U, he 12 (by decide)]
  have hCopy := copy_run (l 11) (l 0) (l 12) (ne (by decide)) (ne (by decide))
    (ne (by decide)) U hU12
  rw [hU11, hU0, List.append_nil] at hCopy
  have vWork (i : Fin 11) (hi : i ≠ 0) : V (q i) = [] := by
    have h₀ : q i ≠ l 0 := fun h =>
      hi (Fin.ext (congrArg (fun x : Fin 13 => x.val) (l.injective h)))
    have h₁ : q i ≠ l 11 := by
      intro h
      have hh := congrArg (fun x : Fin 13 => x.val) (l.injective h)
      have hlt := i.isLt
      change i.val = 11 at hh
      omega
    simp only [V, U, update_of_ne h₀, update_of_ne h₁]
    exact he _ (fun h => h₀ (congrArg l h))
  have v₀ : V (q 0) = words.flatMap delimit := (update_self _ _ _).trans hw
  have vLen : (V (q 0)).length ≤ N := by rw [v₀, ← hw]; exact hsmall
  have hDedup := dedupFrames_run q V words N v₀ vLen
    ⟨vWork 1 (by decide), vWork 2 (by decide), fun i hi =>
      vWork i (fun h => by have hh := congrArg Fin.val h; omega)⟩
  have hResult : words.dedup.flatMap delimit = bitEncode (occurringVars φ) := by
    rw [occurrenceWords_dedup, ← natListWord]
  have hV3 : V (q 3) = [] := vWork 3 (by decide)
  rw [hV3, List.append_nil] at hDedup
  have hW3 : W (l 3) = (words.dedup.flatMap delimit).reverse := update_self _ _ _
  have hW12 : W (l 12) = [] := by simp [W, setTwo, V, hU12]
  have hFinal := move_run (l 3) (l 12) (ne (by decide)) W
  rw [hW3, hW12, List.reverse_reverse, List.append_nil, List.length_reverse] at hFinal
  have hStore : setTwo W (l 3) (l 12) [] (words.dedup.flatMap delimit) =
      setTwo (update S (l 0) []) (l 11) (l 12) names (bitEncode (occurringVars φ)) := by
    have hUnmodify (j : Fin 13) (hj : U (l j) = []) : update U (l j) [] = U := by
      calc
        _ = update U (l j) (U (l j)) := by rw [hj]
        _ = _ := update_eq_self _ _
    have h3 : U (l 3) = [] := by simp [U, he 3 (by decide)]
    have hClear : update W (l 3) [] = U := by
      dsimp only [W, V, setTwo]
      rw [update_idem, update_idem, hUnmodify 0 hU0, hUnmodify 3 h3]
    change update (update W (l 3) []) (l 12) _ = update U (l 12) _
    rw [hClear, hResult]
  rw [hStore] at hFinal
  have hTail := bind_some (q := fun _ => move (l 3) (l 12)) hDedup hFinal
  have hMid := bind_some (q := fun _ => bind (dedupFrames q) (fun _ => move (l 3) (l 12)))
    hCopy hTail
  have hFront := bind_some (q := fun _ => bind (copy (l 11) (l 0) (l 12))
    (fun _ => bind (dedupFrames q) (fun _ => move (l 3) (l 12)))) hMove hMid
  have h := bind_some (q := fun _ => bind (move (l 3) (l 11)) fun _ =>
    bind (copy (l 11) (l 0) (l 12)) fun _ => bind (dedupFrames q) fun _ => move (l 3) (l 12))
    hNames hFront
  refine h.mono ?_
  have hRows : words.length ≤ N := (frameCount_le words).trans (by rwa [← hw])
  have hd := Nat.mul_le_mul_right (7 * N + 9 + (N + 1) * (5 * N + 12))
    (Nat.add_le_add_right hRows 1)
  have hOutLen : (words.flatMap delimit).length ≤ N := by
    rw [← hw]
    exact hsmall
  have ho := (dedupFrames_length_le words).trans hOutLen
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

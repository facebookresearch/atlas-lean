/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Young.SemistandardTableau

/-!
# Dyck words and standard tableaux of rectangular two-row shape

The two rows list the positions of the up steps and down steps in increasing order, starting
at position one. The ballot condition makes the entry in each upper cell smaller than the
entry below it. Conversely, the row of each label gives its step, and any down step in a
prefix has an earlier up step in the same column.

## References

* Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
  Alex Moon, John O. Museus, and Eric Redmon, *On Some Discrete Statistics of Parking Functions*,
  Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 22 (p. 17).
* Hilmar Haukur Gudmundsson, *Dyck paths, standard Young tableaux, and pattern avoiding
  permutations*, arXiv:0912.4747, proof of Theorem 6 (p. 4), opening construction.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "twoRowShape" n:max =>
  YoungDiagram.ofRowLens [n, n] (by simp [List.sortedGE_cons, List.sortedGE_nil])

open Finset

private theorem mem_twoRowShape {n i j : ℕ} : (i, j) ∈ twoRowShape n ↔ i < 2 ∧ j < n := by
  rw [YoungDiagram.mem_ofRowLens]
  by_cases hi : i < 2
  · have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> simp
  · simp [hi]

private def stepPositions (l : List DyckStep) (s : DyckStep) : Finset ℕ :=
  (range l.length).filter fun i => l[i]? = some s

private theorem mem_stepPositions {l : List DyckStep} {s : DyckStep} {i : ℕ} :
    i ∈ stepPositions l s ↔ l[i]? = some s := by
  simp only [stepPositions, mem_filter, mem_range]
  exact and_iff_right_of_imp fun h => (List.getElem?_eq_some_iff.mp h).choose

private theorem card_stepPositions (l : List DyckStep) (s : DyckStep) :
    (stepPositions l s).card = l.count s := by
  have hmap : (List.range l.length).map (fun i => l[i]?) = l.map some := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have hcount := congrArg (List.count (some s)) hmap
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at hcount
  have hnodup : ((List.range l.length).filter (fun i => l[i]? == some s)).Nodup :=
    (List.nodup_range).filter _
  change ((List.range l.length).filter (fun i => l[i]? == some s)).length = _ at hcount
  rw [← List.toFinset_card_of_nodup hnodup] at hcount
  simpa [stepPositions, List.toFinset_filter, List.toFinset_range,
    List.count_map_of_injective, Option.some_injective]
    using hcount

private theorem card_stepPositions_take (l : List DyckStep) (s : DyckStep) (k : ℕ) :
    ((stepPositions l s).filter (· < k)).card = (l.take k).count s := by
  rw [← card_stepPositions]
  congr 1
  ext i
  simp [mem_stepPositions, List.getElem?_take, and_comm]

private theorem card_stepPositions_dyck (w : DyckWord) (s : DyckStep) :
    (stepPositions w.toList s).card = w.semilength := by
  cases s
  · exact card_stepPositions _ _
  · rw [card_stepPositions, w.semilength_eq_count_D]

private def rowPosition (w : DyckWord) (s : DyckStep) : Fin w.semilength ↪o ℕ :=
  (stepPositions w.toList s).orderEmbOfFin (card_stepPositions_dyck w s)

private theorem rowPosition_mem (w : DyckWord) (s : DyckStep) (j : Fin w.semilength) :
    (w.toList)[rowPosition w s j]? = some s :=
  mem_stepPositions.mp (orderEmbOfFin_mem _ _ _)

private theorem card_filter_le_orderEmbOfFin {S : Finset ℕ} {n : ℕ} (h : S.card = n)
    (j : Fin n) : (S.filter (· ≤ S.orderEmbOfFin h j)).card = j.val + 1 := by
  let e := S.orderEmbOfFin h
  have hmap : (S.filter (· ≤ e j)) =
      ((univ : Finset (Fin n)).filter (· ≤ j)).map e.toEmbedding := by
    have he : (univ : Finset (Fin n)).map e.toEmbedding = S := map_orderEmbOfFin_univ _ _
    rw [← he, filter_map]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    exact e.le_iff_le
  change (S.filter (· ≤ e j)).card = _
  rw [hmap, card_map]
  have hcast : (univ : Finset (Fin n)).filter (· ≤ j) =
      (univ : Finset (Fin (j.val + 1))).map (Fin.castLEEmb (Nat.succ_le_of_lt j.isLt)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i.val, Nat.lt_succ_iff.mpr hi⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact Nat.lt_succ_iff.mp i.isLt
  rw [hcast, card_map, card_univ, Fintype.card_fin]

private theorem rowPosition_U_lt_D (w : DyckWord) (j : Fin w.semilength) :
    rowPosition w .U j < rowPosition w .D j := by
  let u := rowPosition w .U j
  let d := rowPosition w .D j
  have hne : u ≠ d := by
    intro he
    have h := rowPosition_mem w .U j
    change w.toList[u]? = _ at h
    rw [he, rowPosition_mem w .D j] at h
    contradiction
  by_contra! hdu
  have hdu' : d < u := lt_of_le_of_ne hdu (Ne.symm hne)
  have hUp : ((stepPositions w.toList .U).filter (· ≤ u)).card = j.val + 1 :=
    card_filter_le_orderEmbOfFin _ _
  have hDown : ((stepPositions w.toList .D).filter (· ≤ d)).card = j.val + 1 :=
    card_filter_le_orderEmbOfFin _ _
  have hballot := w.count_D_le_count_U (d + 1)
  rw [← card_stepPositions_take, ← card_stepPositions_take] at hballot
  simp only [Nat.lt_succ_iff] at hballot
  have hstrict : (stepPositions w.toList .U).filter (· ≤ d) ⊂
      (stepPositions w.toList .U).filter (· ≤ u) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨hm, hle⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hm, hle.trans hdu⟩
    · intro he
      have hm : u ∈ (stepPositions w.toList .U).filter (· ≤ u) :=
        mem_filter.mpr ⟨mem_stepPositions.mpr (rowPosition_mem w .U j), le_rfl⟩
      have hm' : u ∈ (stepPositions w.toList .U).filter (· ≤ d) := he.symm ▸ hm
      exact (not_le_of_gt hdu') (mem_filter.mp hm').2
  have hlt := card_lt_card hstrict
  omega

private def dyckEntry (w : DyckWord) (i j : ℕ) : ℕ :=
  if hj : j < w.semilength then
    if i = 0 then rowPosition w .U ⟨j, hj⟩ + 1
    else if i = 1 then rowPosition w .D ⟨j, hj⟩ + 1 else 0
  else 0

/-- **Tableau of a Dyck word.** For `w` of semilength `n`, place the one-based positions of
its up steps in the first row and of its down steps in the second, in increasing order.
The resulting tableau has shape `(n, n)`. -/
public def dyckWordToTwoRowTableau {n : ℕ} (w : DyckWord) (hw : w.semilength = n) :
    SemistandardYoungTableau (twoRowShape n) where
  entry := dyckEntry w
  row_weak' := by
    intro i j₁ j₂ hj hc
    obtain ⟨hi, hj₂⟩ := mem_twoRowShape.mp hc
    rw [← hw] at hj₂
    have hj₁ := hj.trans hj₂
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · simpa [dyckEntry, hj₁, hj₂] using (rowPosition w .U).monotone
        (show (⟨j₁, hj₁⟩ : Fin w.semilength) ≤ ⟨j₂, hj₂⟩ from hj.le)
    · simpa [dyckEntry, hj₁, hj₂] using (rowPosition w .D).monotone
        (show (⟨j₁, hj₁⟩ : Fin w.semilength) ≤ ⟨j₂, hj₂⟩ from hj.le)
  col_strict' := by
    intro i₁ i₂ j hi hc
    obtain ⟨hi₂, hj⟩ := mem_twoRowShape.mp hc
    rw [← hw] at hj
    have h₁ : i₁ = 0 := by omega
    have h₂ : i₂ = 1 := by omega
    simpa [dyckEntry, hj, h₁, h₂] using rowPosition_U_lt_D w ⟨j, hj⟩
  zeros' := by
    intro i j hc
    rw [mem_twoRowShape, ← hw] at hc
    by_cases hj : j < w.semilength
    · have h₀ : i ≠ 0 := fun h => hc ⟨h ▸ by decide, hj⟩
      have h₁ : i ≠ 1 := fun h => hc ⟨h ▸ by decide, hj⟩
      simp [dyckEntry, hj, h₀, h₁]
    · simp [dyckEntry, hj]

private theorem dyckWordToTwoRowTableau_entry {n : ℕ} (w : DyckWord) (hw : w.semilength = n)
    (r : Fin 2) (j : Fin w.semilength) :
    dyckWordToTwoRowTableau w hw r j = rowPosition w (if r = 0 then .U else .D) j + 1 := by
  change dyckEntry w r j = _
  fin_cases r <;> simp [dyckEntry, j.isLt]

/-- **Row membership in the tableau of a Dyck word.** For a word of semilength `n`, the label
`i + 1` occurs in the first row exactly when step `i` is up, and in the second row exactly
when step `i` is down. Here step indices and column indices start at zero. -/
public theorem dyckWordToTwoRowTableau_row_entries {n : ℕ} (w : DyckWord) (hw : w.semilength = n)
    (i : ℕ) :
    ((∃ j < n, dyckWordToTwoRowTableau w hw 0 j = i + 1) ↔ w.toList[i]? = some DyckStep.U) ∧
    ((∃ j < n, dyckWordToTwoRowTableau w hw 1 j = i + 1) ↔ w.toList[i]? = some DyckStep.D) := by
  have hr (r : Fin 2) : (∃ j < n, dyckWordToTwoRowTableau w hw r j = i + 1) ↔
      w.toList[i]? = some (if r = 0 then .U else .D) := by
    have hrow : (∃ j < n, dyckWordToTwoRowTableau w hw r j = i + 1) ↔
        ∃ j : Fin w.semilength, dyckWordToTwoRowTableau w hw r j = i + 1 := by
      exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hw.symm ▸ hj⟩, h⟩,
        fun ⟨j, h⟩ => ⟨j, hw ▸ j.isLt, h⟩⟩
    rw [hrow]
    simp only [dyckWordToTwoRowTableau_entry, Nat.add_right_cancel_iff]
    change i ∈ Set.range (rowPosition w _) ↔ _
    rw [rowPosition, range_orderEmbOfFin]
    exact mem_stepPositions
  exact ⟨by simpa using hr 0, by simpa using hr 1⟩

private def RectangularStandard {n : ℕ} (T : SemistandardYoungTableau (twoRowShape n)) : Prop :=
  (∀ c ∈ twoRowShape n, ∀ c' ∈ twoRowShape n, T c.1 c.2 = T c'.1 c'.2 → c = c') ∧
    ∀ c ∈ twoRowShape n, 1 ≤ T c.1 c.2 ∧ T c.1 c.2 ≤ 2 * n

private theorem dyckWordToTwoRowTableau_standard {n : ℕ} (w : DyckWord) (hw : w.semilength = n) :
    RectangularStandard (dyckWordToTwoRowTableau w hw) := by
  have hlength : w.toList.length = 2 * n := by rw [← hw, w.two_mul_semilength_eq_length]
  constructor
  · rintro ⟨r, j⟩ hrj ⟨r', j'⟩ hrj' he
    obtain ⟨hr, hj⟩ := mem_twoRowShape.mp hrj
    obtain ⟨hr', hj'⟩ := mem_twoRowShape.mp hrj'
    rw [← hw] at hj hj'
    let a : Fin 2 := ⟨r, hr⟩
    let b : Fin 2 := ⟨r', hr'⟩
    let s : Fin 2 → DyckStep := fun r => if r = 0 then .U else .D
    have hs : Function.Injective s := by decide
    change dyckWordToTwoRowTableau w hw a (⟨j, hj⟩ : Fin w.semilength) =
      dyckWordToTwoRowTableau w hw b (⟨j', hj'⟩ : Fin w.semilength) at he
    rw [dyckWordToTwoRowTableau_entry, dyckWordToTwoRowTableau_entry,
      Nat.add_right_cancel_iff] at he
    have hrs : s a = s b := by
      have ha := rowPosition_mem w (s a) ⟨j, hj⟩
      rw [he, rowPosition_mem] at ha
      exact (Option.some.inj ha).symm
    have hab : a = b := hs hrs
    have hrr : r = r' := congrArg Fin.val hab
    have hje : (⟨j, hj⟩ : Fin w.semilength) = ⟨j', hj'⟩ :=
      (rowPosition w (s a)).injective (by
        change rowPosition w (s a) _ = rowPosition w (s b) _ at he
        rw [← hrs] at he
        exact he)
    exact Prod.ext hrr (congrArg Fin.val hje)
  · rintro ⟨r, j⟩ hrj
    obtain ⟨hr, hj⟩ := mem_twoRowShape.mp hrj
    rw [← hw] at hj
    change 1 ≤ dyckWordToTwoRowTableau w hw (⟨r, hr⟩ : Fin 2) (⟨j, hj⟩ : Fin w.semilength) ∧
      dyckWordToTwoRowTableau w hw r j ≤ 2 * n
    rw [dyckWordToTwoRowTableau_entry]
    have hh := (List.getElem?_eq_some_iff.mp (rowPosition_mem w
      (if (⟨r, hr⟩ : Fin 2) = 0 then .U else .D) ⟨j, hj⟩)).choose
    change 1 ≤ rowPosition w _ _ + 1 ∧ rowPosition w _ _ + 1 ≤ 2 * n
    omega

private noncomputable def tableauPositionEquiv {n : ℕ}
    (T : SemistandardYoungTableau (twoRowShape n))
    (hT : RectangularStandard T) : (Fin 2 × Fin n) ≃ Fin (2 * n) := by
  have hb (r : Fin 2) (j : Fin n) : 1 ≤ T r j ∧ T r j ≤ 2 * n :=
    hT.2 (r, j) (mem_twoRowShape.mpr ⟨r.isLt, j.isLt⟩)
  refine Equiv.ofBijective (fun c => ⟨T c.1 c.2 - 1, by have := hb c.1 c.2; omega⟩) ?_
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro c c' he
  have h₀ := hb c.1 c.2
  have h₁ := hb c'.1 c'.2
  have he' : T c.1 c.2 - 1 = T c'.1 c'.2 - 1 := congrArg Fin.val he
  have hentry : T c.1 c.2 = T c'.1 c'.2 := by omega
  have h := hT.1 _ (mem_twoRowShape.mpr ⟨c.1.isLt, c.2.isLt⟩) _
    (mem_twoRowShape.mpr ⟨c'.1.isLt, c'.2.isLt⟩) hentry
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem exists_dyckWord_of_tableau {n : ℕ} (T : SemistandardYoungTableau (twoRowShape n))
    (hT : RectangularStandard T) : ∃ w : DyckWord, w.semilength = n ∧
      ∀ (r : Fin 2) (j : Fin n),
        w.toList[T r j - 1]? = some (if r = 0 then .U else .D) := by
  classical
  let e := tableauPositionEquiv T hT
  let s : Fin 2 → DyckStep := fun r => if r = 0 then .U else .D
  have hs : Function.Injective s := by decide
  let l := List.ofFn fun i => s (e.symm i).1
  have hlen : l.length = 2 * n := List.length_ofFn
  have hget (i : Fin (2 * n)) : l[i.val]? = some (s (e.symm i).1) := by simp [l]
  have heval (r : Fin 2) (j : Fin n) : (e (r, j)).val = T r j - 1 := rfl
  have hfilt (r : Fin 2) (k : ℕ) :
      (l.take k).count (s r) = (univ.filter fun j : Fin n => T r j - 1 < k).card := by
    rw [← card_stepPositions_take]
    let emb : Fin n ↪ ℕ := ⟨fun j => (e (r, j)).val,
      fun j j' hj => congrArg Prod.snd (e.injective (Fin.ext hj))⟩
    rw [← card_map emb]
    congr 1
    ext i
    simp only [mem_filter, mem_stepPositions, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hi, hik⟩
      have hin : i < 2 * n := by
        rw [← hlen]
        exact (List.getElem?_eq_some_iff.mp hi).choose
      let p : Fin (2 * n) := ⟨i, hin⟩
      have hh := (hget p).symm.trans hi
      have hr : (e.symm p).1 = r := hs (Option.some.inj hh)
      have he : e (r, (e.symm p).2) = p := by
        conv_lhs => rw [← hr]
        exact e.apply_symm_apply p
      exact ⟨(e.symm p).2, by rwa [← heval, he], congrArg Fin.val he⟩
    · rintro ⟨j, hj, rfl⟩
      change l[(e (r, j)).val]? = some (s r) ∧ (e (r, j)).val < k
      refine ⟨?_, by rwa [heval]⟩
      rw [hget, e.symm_apply_apply]
  have hfull (r : Fin 2) : l.count (s r) = n := by
    have h := hfilt r l.length
    rw [List.take_length] at h
    have hbound (j : Fin n) : T r j - 1 < l.length := by rw [← heval, hlen]; exact Fin.isLt _
    simpa [hbound] using h
  have hU : l.count .U = n := hfull 0
  have hD : l.count .D = n := hfull 1
  refine ⟨⟨l, hU.trans hD.symm, fun k => ?_⟩, hU, fun r j => ?_⟩
  · change (l.take k).count (s 1) ≤ (l.take k).count (s 0)
    rw [hfilt, hfilt]
    apply card_le_card
    intro j hj
    have hh : T 1 j - 1 < k := (mem_filter.mp hj).2
    have hc : T 0 j < T 1 j := T.col_strict (by decide) (mem_twoRowShape.mpr ⟨by decide, j.isLt⟩)
    exact mem_filter.mpr ⟨mem_univ _, show T 0 j - 1 < k by omega⟩
  · change l[T r j - 1]? = _
    rw [← heval, hget, e.symm_apply_apply]

private theorem dyckWordToTwoRowTableau_surj {n : ℕ} (T : SemistandardYoungTableau (twoRowShape n))
    (hT : RectangularStandard T) :
    ∃ (w : DyckWord) (hw : w.semilength = n), dyckWordToTwoRowTableau w hw = T := by
  obtain ⟨w, hw, hget⟩ := exists_dyckWord_of_tableau T hT
  refine ⟨w, hw, ?_⟩
  apply SemistandardYoungTableau.ext
  intro r j
  by_cases h : (r, j) ∈ twoRowShape n
  · obtain ⟨hr, hj⟩ := mem_twoRowShape.mp h
    let a : Fin 2 := ⟨r, hr⟩
    let s : DyckStep := if a = 0 then .U else .D
    have hu (k : Fin w.semilength) : T r k - 1 ∈ stepPositions w.toList s :=
      mem_stepPositions.mpr (hget a ⟨k, hw ▸ k.isLt⟩)
    have hpos (k : Fin w.semilength) : 1 ≤ T r k :=
      (hT.2 _ (mem_twoRowShape.mpr ⟨hr, hw ▸ k.isLt⟩)).1
    have hm : StrictMono (fun k : Fin w.semilength => T r k - 1) := by
      intro k k' hkk'
      have hk : (r, ↑k) ∈ twoRowShape n := mem_twoRowShape.mpr ⟨hr, hw ▸ k.isLt⟩
      have hk' : (r, ↑k') ∈ twoRowShape n := mem_twoRowShape.mpr ⟨hr, hw ▸ k'.isLt⟩
      have hle := T.row_weak hkk' hk'
      have hne : T r k ≠ T r k' := fun he =>
        (ne_of_lt hkk') (Fin.ext (congrArg Prod.snd (hT.1 _ hk _ hk' he)))
      have := hpos k
      change T r k - 1 < T r k' - 1
      omega
    have he := congrFun (orderEmbOfFin_unique (card_stepPositions_dyck w s) hu hm)
      (⟨j, hw.symm ▸ hj⟩ : Fin w.semilength)
    have hp := hpos ⟨j, hw.symm ▸ hj⟩
    change dyckWordToTwoRowTableau w hw a (⟨j, hw.symm ▸ hj⟩ : Fin w.semilength) = T r j
    rw [dyckWordToTwoRowTableau_entry]
    change rowPosition w s (⟨j, hw.symm ▸ hj⟩ : Fin w.semilength) + 1 = T r j
    change T r j - 1 = rowPosition w s (⟨j, hw.symm ▸ hj⟩ : Fin w.semilength) at he
    exact he.symm ▸ Nat.sub_add_cancel hp
  · rw [(dyckWordToTwoRowTableau w hw).zeros h, T.zeros h]

private theorem dyckWordToTwoRowTableau_inj {n : ℕ} {w w' : DyckWord}
    (hw : w.semilength = n) (hw' : w'.semilength = n)
    (he : dyckWordToTwoRowTableau w hw = dyckWordToTwoRowTableau w' hw') : w = w' := by
  apply DyckWord.ext
  apply List.ext_getElem
  · rw [← w.two_mul_semilength_eq_length, ← w'.two_mul_semilength_eq_length, hw, hw']
  · intro i hi hi'
    have hstep := DyckStep.dichotomy w.toList[i]
    obtain h | h := hstep
    · have hu : w.toList[i]? = some DyckStep.U := List.getElem?_eq_some_iff.mpr ⟨hi, h⟩
      have hm := (dyckWordToTwoRowTableau_row_entries w hw i).1.mpr hu
      rw [he] at hm
      rw [h]
      exact ((List.getElem?_eq_some_iff.mp
        ((dyckWordToTwoRowTableau_row_entries w' hw' i).1.mp hm)).choose_spec).symm
    · have hd : w.toList[i]? = some DyckStep.D := List.getElem?_eq_some_iff.mpr ⟨hi, h⟩
      have hm := (dyckWordToTwoRowTableau_row_entries w hw i).2.mpr hd
      rw [he] at hm
      rw [h]
      exact ((List.getElem?_eq_some_iff.mp
        ((dyckWordToTwoRowTableau_row_entries w' hw' i).2.mp hm)).choose_spec).symm

/-- **Gudmundsson's bijection between Dyck words and standard Young tableaux.** For every $n$
there is a map $f$ from Dyck words to semistandard Young tableaux of the two-row shape $(n, n)$
with the following two properties. First, for every Dyck word $w$ of semilength $n$ and every
$i \ge 1$, if the $i$th letter of $w$ is an up step $U$ then $i$ is an entry of the first row of
$f(w)$, and if it is a down step $D$ then $i$ is an entry of the second row. Second, $f$
restricts to a bijection from the Dyck words of semilength $n$ onto the standard tableaux of
shape $(n, n)$, that is, those whose $2n$ entries are distinct and lie in $\{1, \dots, 2n\}$.

Since $f(w)$ is standard, $i$ lies in the first row of $f(w)$ exactly when the $i$th letter of $w$
is $U$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6,
Lemma 22 (Gudmundsson, Theorem 6) (`jis-2024-24.8.6-lem-22`). -/
public theorem exists_dyckWord_standardYoungTableau_bijOn (n : ℕ) :
    ∃ f : DyckWord → SemistandardYoungTableau (twoRowShape n),
      (∀ w : DyckWord, w.semilength = n → ∀ i : ℕ,
        (w.toList[i]? = some DyckStep.U → ∃ j < n, f w 0 j = i + 1) ∧
        (w.toList[i]? = some DyckStep.D → ∃ j < n, f w 1 j = i + 1)) ∧
      Set.BijOn f {w | w.semilength = n}
        {T | (∀ c ∈ twoRowShape n,
            ∀ c' ∈ twoRowShape n, T c.1 c.2 = T c'.1 c'.2 → c = c') ∧
          ∀ c ∈ twoRowShape n, 1 ≤ T c.1 c.2 ∧ T c.1 c.2 ≤ 2 * n} := by
  classical
  let f (w : DyckWord) := if hw : w.semilength = n then dyckWordToTwoRowTableau w hw
    else SemistandardYoungTableau.highestWeight (twoRowShape n)
  have hf (w : DyckWord) (hw : w.semilength = n) : f w = dyckWordToTwoRowTableau w hw := by
    simp only [f, dite_eq_left hw]
  refine ⟨f, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro w hw i
    rw [hf w hw]
    exact ⟨(dyckWordToTwoRowTableau_row_entries w hw i).1.mpr,
      (dyckWordToTwoRowTableau_row_entries w hw i).2.mpr⟩
  · intro w hw
    rw [hf w hw]
    exact dyckWordToTwoRowTableau_standard w hw
  · intro w hw w' hw' he
    rw [hf w hw, hf w' hw'] at he
    exact dyckWordToTwoRowTableau_inj hw hw' he
  · intro T hT
    obtain ⟨w, hw, he⟩ := dyckWordToTwoRowTableau_surj T hT
    exact ⟨w, hw, (hf w hw).trans he⟩

end MetaMathlibExt

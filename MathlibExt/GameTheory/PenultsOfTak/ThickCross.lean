/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PenultsOfTak
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Thick Crosses in Impartial Tak penults

The Thick Cross at $(r, c)$ is the $4 \times 4$ window of rows $r, \dots, r + 3$ and columns
$c, \dots, c + 3$ without its four corners. `MetaMathlibExt.impartialTak_penult_thickCross` shows
that every Impartial Tak penult has at least three tokens in every Thick Cross on the board.

The proof is a finite check on the window, with its corners treated as occupied. For every set of
at most two tokens in the Thick Cross it finds an empty cell among the four middle cells, and a
set of tokens closed under adjacency to tokens that contains every occupied cell on the window's
rim and has no cell adjacent to that empty cell. A token there cannot open a winning reply in a
penult, by `not_takPenult_of_cut`.

## References

* [B. Alexeev, P. Ellis, M. Richter and T. A. Thanatipanonda, *The Penults of Tak: Adventures in
  Impartial, Normal-Play, Positional Games* (Proposition 10 and Proposition 11,
  pp. 13–14)][alexeev2025penults]
-/

namespace MetaMathlibExt

section ThickCross

private abbrev Cell (n : ℕ) := Fin n × Fin n

private def onEdge {n : ℕ} (p : Cell n) : Prop :=
  p.1.val = 0 ∨ p.1.val + 1 = n ∨ p.2.val = 0 ∨ p.2.val + 1 = n

private abbrev Slot := Fin 16
private abbrev Mask := BitVec 16

-- Slots and mask bits are numbered in row-major order, starting at zero.
private abbrev coord : Slot ≃ Fin 4 × Fin 4 := (finProdFinEquiv (m := 4) (n := 4)).symm

-- The four middle cells of the window.
private def interior (i : Slot) : Prop :=
  0 < (coord i).1.val ∧ (coord i).1.val < 3 ∧ 0 < (coord i).2.val ∧ (coord i).2.val < 3

-- The four corners of the window, which the Thick Cross leaves out.
private def corner (i : Slot) : Prop :=
  ((coord i).1.val = 0 ∨ (coord i).1.val = 3) ∧ ((coord i).2.val = 0 ∨ (coord i).2.val = 3)

private instance : DecidablePred corner := fun i => by unfold corner; infer_instance

private def innerMask : Mask := 0b0000_0110_0110_0000
private def cornerMask : Mask := 0b1001_0000_0000_1001
private def beforeLastColumn : Mask := 0b0111_0111_0111_0111
private def afterFirstColumn : Mask := 0b1110_1110_1110_1110

private theorem innerMask_spec : ∀ i : Slot, innerMask.getLsbD i = true ↔ interior i := by
  unfold interior
  decide

private theorem cornerMask_spec : ∀ i : Slot, cornerMask.getLsbD i = true ↔ corner i := by
  unfold corner
  decide

-- The column masks prevent horizontal steps from wrapping around a row.
private def neighbors (s : Mask) : Mask :=
  ((s &&& beforeLastColumn) <<< (1 : ℕ)) ||| ((s &&& afterFirstColumn) >>> (1 : ℕ)) |||
    (s <<< (4 : ℕ)) ||| (s >>> (4 : ℕ))

private theorem neighbor_bit {f : Mask} {i j : Slot}
    (h : takAdjacent (coord i) (coord j)) (hi : f.getLsbD i = true) :
    (neighbors f).getLsbD j = true := by
  have geom : ∀ i j : Slot,
      Nat.dist (coord i).1.val (coord j).1.val + Nat.dist (coord i).2.val (coord j).2.val = 1 →
      (1 ≤ j.val ∧ i.val = j.val - 1 ∧ beforeLastColumn.getLsbD i = true) ∨
      (i.val = 1 + j.val ∧ afterFirstColumn.getLsbD i = true) ∨
      (4 ≤ j.val ∧ i.val = j.val - 4) ∨ i.val = 4 + j.val := by decide
  have hj := j.isLt
  simp only [neighbors, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and]
  rcases geom i j (takAdjacent_iff_dist_eq_one.mp h) with
    ⟨hj', e, hm⟩ | ⟨e, hm⟩ | ⟨hj', e⟩ | e
  · simp [← e, hi, hm, Nat.not_lt.mpr hj']
  · simp [← e, hi, hm]
  · simp [← e, hi, Nat.not_lt.mpr hj']
  · simp [← e, hi]

private def extend (s f : Mask) : Mask := f ||| (s &&& neighbors f)

private def flood (s : Mask) : ℕ → Mask
  | 0 => s &&& ~~~innerMask
  | k + 1 => extend s (flood s k)

private theorem bit_flood_of_boundary {s : Mask} {i : Slot} (hi : ¬ interior i)
    (hs : s.getLsbD i = true) (k : ℕ) : (flood s k).getLsbD i = true := by
  induction k with
  | zero =>
    have h : innerMask.getLsbD i = false := Bool.eq_false_iff.mpr (mt (innerMask_spec i).mp hi)
    simp only [flood, BitVec.getLsbD_and, BitVec.getLsbD_not, h, hs, i.isLt,
      decide_true, Bool.not_false, Bool.and_self]
  | succ k ih => simp [flood, extend, ih]

-- Try the occupied set itself first: it suffices if some Cross in the window is empty.
-- Otherwise grow from the occupied rim. Check stability, not just the round count.
private def uncovered (s f : Mask) : Bool := (s ||| neighbors f) &&& innerMask != innerMask

private def good (s : Mask) : Bool :=
  uncovered s s || (let f := flood s 3; (extend s f == f) && uncovered s f)

private theorem uncovered_sound {s f : Mask} (h : uncovered s f = true) :
    ∃ i : Slot, interior i ∧ s.getLsbD i = false ∧ (neighbors f).getLsbD i = false := by
  classical
  have hne : (s ||| neighbors f) &&& innerMask ≠ innerMask := by simpa [uncovered] using h
  simp only [ne_eq, BitVec.eq_of_getLsbD_eq_iff] at hne
  push Not at hne
  obtain ⟨i, hi, hdiff⟩ := hne
  refine ⟨⟨i, hi⟩, ?_⟩
  have hm : innerMask.getLsbD i = true := by
    cases e : innerMask.getLsbD i <;> simp_all
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, hm, Bool.and_true] at hdiff
  exact ⟨(innerMask_spec ⟨i, hi⟩).mp hm,
    Bool.eq_false_iff.mpr (fun e => hdiff (Bool.or_eq_true_iff.mpr (.inl e))),
    Bool.eq_false_iff.mpr (fun e => hdiff (Bool.or_eq_true_iff.mpr (.inr e)))⟩

private def bit (i : Slot) : Mask := (1 : Mask) <<< i.val

private theorem bit_at (i j : Slot) : (bit i).getLsbD j = decide (j = i) := by
  change ((1#16) <<< i.val).getLsbD j = decide (j = i)
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  simp only [j.isLt, decide_true, Bool.true_and, Fin.ext_iff]
  by_cases h : j.val = i.val
  · simp [h]
  · by_cases h' : j.val < i.val
    · simp [h, h']
    · have hsub : j.val - i.val ≠ 0 := by omega
      simp [h, h', hsub]

-- The twelve cells of the Thick Cross.
private def crossSlots : List Slot :=
  (List.finRange 16).filter fun i => !cornerMask.getLsbD i

-- Enumerate both choices at each cell of the Thick Cross, up to `budget` tokens.
private def check (slots : List Slot) (budget : ℕ) (s : Mask) : Bool :=
  match slots with
  | [] => good s
  | i :: rest => check rest budget s &&
    (if 1 ≤ budget then check rest (budget - 1) (s ||| bit i) else true)

-- The kernel reduces the Boolean search over all sets of at most two tokens in the Thick Cross.
private theorem check_crossSlots : check crossSlots 2 cornerMask = true := by decide +kernel

-- The search includes the bits of any set of at most `b` cells of the list.
private theorem check_sound {slots : List Slot} {T : Finset Slot} (hT : T ⊆ slots.toFinset)
    {b : ℕ} (hb : T.card ≤ b) {s : Mask} (h : check slots b s = true) :
    ∃ u : Mask, good u = true ∧ ∀ i : Slot, u.getLsbD i = (s.getLsbD i || decide (i ∈ T)) := by
  induction slots generalizing T b s with
  | nil =>
    have he : T = ∅ := Finset.subset_empty.mp (by simpa using hT)
    exact ⟨s, h, by simp [he]⟩
  | cons x rest ih =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hx : x ∈ T
    · have hsub : T.erase x ⊆ rest.toFinset := by
        intro i hi
        have ⟨hne, hiT⟩ := Finset.mem_erase.mp hi
        simpa [hne] using hT hiT
      have hcard : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
      have hxB : 1 ≤ b := by omega
      have hb' : (T.erase x).card ≤ b - 1 := by omega
      obtain ⟨u, hu, hbits⟩ := ih hsub hb' (by simpa only [ite_eq_left hxB] using h.2)
      refine ⟨u, hu, fun i => ?_⟩
      rw [hbits i, BitVec.getLsbD_or, bit_at, Bool.or_assoc]
      by_cases hi : i = x
      · subst i
        simp [hx]
      · simp [hi, Finset.mem_erase]
    · have hsub : T ⊆ rest.toFinset := by
        intro i hi
        have hne : i ≠ x := fun e => hx (e ▸ hi)
        simpa [hne] using hT hi
      exact ih hsub hb h.1

-- Recover a closed set of occupied slots and a middle hole not adjacent to it.
private theorem fewTokens_cut (T : Finset Slot) (hT : (T.filter fun i => ¬ corner i).card ≤ 2) :
    ∃ (p : Slot) (A : Set Slot), interior p ∧ p ∉ T ∧ A ⊆ (T : Set Slot) ∧
      (∀ i ∈ T, ¬ interior i → i ∈ A) ∧
      (∀ i ∈ A, ∀ j ∈ T, takAdjacent (coord i) (coord j) → j ∈ A) ∧
      (∀ i ∈ A, ¬ takAdjacent (coord i) (coord p)) := by
  let U := T ∩ crossSlots.toFinset
  have hU : U = T.filter fun i => ¬ corner i := by
    ext i
    simp only [U, Finset.mem_inter, Finset.mem_filter, crossSlots, List.mem_toFinset,
      List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true', ← cornerMask_spec,
      Bool.not_eq_true]
  have hb : U.card ≤ 2 := hU ▸ hT
  obtain ⟨s, hs, hbits⟩ := check_sound (T := U) Finset.inter_subset_right hb check_crossSlots
  have hmem (i : Slot) (hi : i ∈ T) : s.getLsbD i = true := by
    rw [hbits i]
    cases hc : cornerMask.getLsbD i
    · have hiU : i ∈ U := Finset.mem_inter.mpr ⟨hi, by simp only [crossSlots,
          List.mem_toFinset, List.mem_filter, List.mem_finRange, hc, Bool.not_false, and_self]⟩
      simp [hiU]
    · simp
  have hcut : ∃ f : Mask, uncovered s f = true ∧
      (∀ i : Slot, ¬ interior i → s.getLsbD i = true → f.getLsbD i = true) ∧
      (∀ i j : Slot, f.getLsbD i = true → s.getLsbD j = true →
        takAdjacent (coord i) (coord j) → f.getLsbD j = true) := by
    rcases Bool.or_eq_true_iff.mp (show uncovered s s || _ = true from hs) with h | h
    · exact ⟨s, h, fun _ _ hi => hi, fun _ _ _ hj _ => hj⟩
    · let f := flood s 3
      obtain ⟨hstable, hu⟩ : (extend s f == f) = true ∧ uncovered s f = true :=
        Bool.and_eq_true_iff.mp h
      refine ⟨f, hu, fun _ hi hb => bit_flood_of_boundary hi hb 3, fun i j hi hj hxy => ?_⟩
      have he := congrArg (fun m : Mask => m.getLsbD j) (eq_of_beq hstable)
      simpa [extend, hj, neighbor_bit hxy hi] using he.symm
  obtain ⟨f, hu, hedge, hclosed⟩ := hcut
  obtain ⟨p, hp, hps, hpn⟩ := uncovered_sound hu
  refine ⟨p, {i | i ∈ T ∧ f.getLsbD i = true}, hp, fun h => ?_, fun i hi => hi.1,
    fun i hi hiB => ⟨hi, hedge i hiB (hmem i hi)⟩,
    fun i hi j hj hadj => ⟨hj, hclosed i j hi.2 (hmem j hj) hadj⟩, fun i hi hadj => ?_⟩
  · exact Bool.noConfusion ((hmem p h).symm.trans hps)
  · exact Bool.noConfusion ((neighbor_bit hadj hi.2).symm.trans hpn)

private def windowMap {n r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n) : Slot ↪ Cell n :=
  coord.toEmbedding.trans
    (((Fin.natAddEmb r).trans (Fin.castLEEmb hr)).prodMap
      ((Fin.natAddEmb c).trans (Fin.castLEEmb hc)))

private theorem windowMap_vals {n r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n) (i : Slot) :
    (windowMap hr hc i).1.val = r + (coord i).1.val ∧
      (windowMap hr hc i).2.val = c + (coord i).2.val := ⟨rfl, rfl⟩

private theorem mem_range_windowMap {n r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n) {p : Cell n} :
    p ∈ Set.range (windowMap hr hc) ↔
      r ≤ p.1.val ∧ p.1.val < r + 4 ∧ c ≤ p.2.val ∧ p.2.val < c + 4 := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨hi, hj⟩ := windowMap_vals hr hc i
    have := (coord i).1.isLt
    have := (coord i).2.isLt
    omega
  · rintro ⟨hp₁, hp₂, hp₃, hp₄⟩
    let x : Fin 4 × Fin 4 := (⟨p.1.val - r, by omega⟩, ⟨p.2.val - c, by omega⟩)
    refine ⟨coord.symm x, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · rw [(windowMap_vals hr hc _).1, Equiv.apply_symm_apply]
      exact Nat.add_sub_of_le hp₁
    · rw [(windowMap_vals hr hc _).2, Equiv.apply_symm_apply]
      exact Nat.add_sub_of_le hp₃

private theorem windowMap_adjacent {n r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n)
    {i j : Slot} : takAdjacent (windowMap hr hc i) (windowMap hr hc j) ↔
      takAdjacent (coord i) (coord j) := by
  obtain ⟨hi, hi'⟩ := windowMap_vals hr hc i
  obtain ⟨hj, hj'⟩ := windowMap_vals hr hc j
  rw [takAdjacent_iff_dist_eq_one, takAdjacent_iff_dist_eq_one, hi, hi', hj, hj',
    Nat.dist_add_add_left, Nat.dist_add_add_left]

private theorem not_onEdge_windowInterior {n r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n)
    {i : Slot} (hi : interior i) : ¬ onEdge (windowMap hr hc i) := by
  obtain ⟨h₁, h₂⟩ := windowMap_vals hr hc i
  unfold interior at hi
  unfold onEdge
  omega

private theorem mem_window_of_adjacent_interior {n r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n)
    {i : Slot} (hi : interior i) {x : Cell n} (h : takAdjacent x (windowMap hr hc i)) :
    x ∈ Set.range (windowMap hr hc) := by
  obtain ⟨h₁, h₂⟩ := windowMap_vals hr hc i
  rw [takAdjacent_iff_dist_eq_one, h₁, h₂, Nat.dist, Nat.dist] at h
  unfold interior at hi
  rw [mem_range_windowMap]
  omega

-- The tokens of the Thick Cross, read through the window.
private theorem card_local_eq_card_thickCross {n r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n)
    (S : Finset (Cell n)) :
    ((Finset.univ.filter fun i => windowMap hr hc i ∈ S).filter fun i => ¬ corner i).card =
      (S.filter fun p => r ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < r + 4 ∧ c ≤ (p.2 : ℕ) ∧
        (p.2 : ℕ) < c + 4 ∧
        ¬(((p.1 : ℕ) = r ∨ (p.1 : ℕ) = r + 3) ∧ ((p.2 : ℕ) = c ∨ (p.2 : ℕ) = c + 3))).card := by
  let e := windowMap hr hc
  rw [← Finset.card_map e]
  congr 1
  ext p
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨hi, hcorner⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := windowMap_vals hr hc i
    have := (coord i).1.isLt
    have := (coord i).2.isLt
    unfold corner at hcorner
    refine ⟨hi, ?_⟩
    simp only [e, h₁, h₂]
    omega
  · rintro ⟨hpS, hp₁, hp₂, hp₃, hp₄, hcorner⟩
    obtain ⟨i, rfl⟩ := (mem_range_windowMap hr hc).mpr ⟨hp₁, hp₂, hp₃, hp₄⟩
    obtain ⟨h₁, h₂⟩ := windowMap_vals hr hc i
    refine ⟨i, ⟨hpS, ?_⟩, rfl⟩
    unfold corner
    rw [h₁, h₂] at hcorner
    omega

/-- **Every Thick Cross holds three tokens of an Impartial Tak penult.** Impartial Tak is the
placement game on the $n \times n$ board whose play ends once the tokens contain a road. Index the
rows and columns by $0, \dots, n - 1$, let $S$ be an Impartial Tak penult on the $n \times n$
board, and let $r, c$ be natural numbers with $r + 4 \le n$ and $c + 4 \le n$. The Thick Cross at
$(r, c)$ is the $4 \times 4$ window of cells in rows $r, \dots, r + 3$ and columns
$c, \dots, c + 3$ with its four corners $(r, c)$, $(r, c + 3)$, $(r + 3, c)$ and
$(r + 3, c + 3)$ removed. Then at least $3$ cells of the Thick Cross belong to $S$.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Proposition 11 (`integers-2025-G1-prop-11`). -/
public theorem impartialTak_penult_thickCross {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : placementPenult takHasRoad S) {r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n) :
    3 ≤ (S.filter fun p => r ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < r + 4 ∧ c ≤ (p.2 : ℕ) ∧
      (p.2 : ℕ) < c + 4 ∧
      ¬(((p.1 : ℕ) = r ∨ (p.1 : ℕ) = r + 3) ∧ ((p.2 : ℕ) = c ∨ (p.2 : ℕ) = c + 3))).card := by
  classical
  let e := windowMap hr hc
  let T := Finset.univ.filter fun i => e i ∈ S
  have memT (i) : i ∈ T ↔ e i ∈ S := by simp [T]
  rw [← card_local_eq_card_thickCross hr hc S]
  by_contra! hsmall
  obtain ⟨p, A, hp, hpT, hAT, hboundary, hclosed, hfree⟩ :=
    fewTokens_cut T (Nat.lt_succ_iff.mp hsmall)
  let B : Set (Cell n) := (Set.range e)ᶜ ∪ e '' A
  have hsep (i : Slot) (hi : i ∈ A) : i ∈ T := hAT hi
  have hpS : e p ∉ S := mt (memT p).mpr hpT
  have hpB : e p ∉ B := by
    rintro (hout | ⟨i, hi, heq⟩)
    · exact hout ⟨p, rfl⟩
    · exact hpT (e.injective heq ▸ hsep i hi)
  apply not_takPenult_of_cut hpS hpB _ _ hS
  · intro x hx hxE
    by_cases hxW : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hxW
      have hi : ¬ interior i := fun h => not_onEdge_windowInterior hr hc h hxE
      have hxS := (Finset.mem_insert.mp hx).resolve_left (fun eq => hi (e.injective eq ▸ hp))
      exact Or.inr ⟨i, hboundary i ((memT i).mpr hxS) hi, rfl⟩
    · exact Or.inl hxW
  · intro x hx y hy hadj
    by_cases hyW : y ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hyW
      rcases hx with hx | ⟨i, hi, rfl⟩
      · have hj : ¬ interior j := fun h => hx (mem_window_of_adjacent_interior hr hc h hadj)
        have hyS := (Finset.mem_insert.mp hy).resolve_left (fun eq => hj (e.injective eq ▸ hp))
        exact Or.inr ⟨j, hboundary j ((memT j).mpr hyS) hj, rfl⟩
      · have hadj' := (windowMap_adjacent hr hc).mp hadj
        rcases Finset.mem_insert.mp hy with heq | hjS
        · exact (hfree i hi (e.injective heq ▸ hadj')).elim
        · exact Or.inr ⟨j, hclosed i hi j ((memT j).mpr hjS) hadj', rfl⟩
    · exact Or.inl hyW

end ThickCross

end MetaMathlibExt

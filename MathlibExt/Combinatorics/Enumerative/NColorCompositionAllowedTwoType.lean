/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Chain
public import MathlibExt.Combinatorics.Enumerative.NColorCompositionBinomialSum
import Init.Data.List.SplitOn.Lemmas

/-!
# Colored compositions and two kinds of unit parts

For Hopkins and Wang's Theorem 5, split the word at each token `2`. Each alternating run of
length `k` encodes a part of size `k + 2`, colored `2` if it starts with `0` or is empty,
and `3` if it starts with `1`. Each separator weighs `2`, and there is one more run than
separator, so the colored composition has total weight two more than the word.

The public declarations retain their original namespace.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-- **Compositions with two types of part 1 and no equal adjacent 1s.** For a natural
number $n$, $C^*_{1,2}(n)$ is the set of compositions of $n$ whose parts are $1_1$, $1_2$
(two types of part of size $1$) and $2$, such that no two adjacent parts are parts $1$ of
the same type.

A composition is encoded as a list over the symbols $0$, $1$, $2$, where $0$ and $1$ stand
for $1_1$ and $1_2$ and the symbol $2$ stands for the part $2$. -/
def TwoTypeComp (n : ℕ) : Type :=
  { l : List (Fin 3) //
    (l.map (fun s => if s.val < 2 then 1 else 2)).sum = n ∧
      l.IsChain (fun x y => 2 ≤ x.val ∨ 2 ≤ y.val ∨ x ≠ y) }

private abbrev adjacent (a b : Fin 3) : Prop := 2 ≤ a.val ∨ 2 ≤ b.val ∨ a ≠ b

private abbrev weight (w : List (Fin 3)) : ℕ :=
  (w.map (fun x => if x.val < 2 then 1 else 2)).sum

private abbrev ValidPart (p : ℕ × ℕ) : Prop :=
  1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ (p.2 = 2 ∨ p.2 = 3)

private def flipUnit (a : Fin 3) : Fin 3 := if a = 1 then 0 else 1

private def alternatingRun : ℕ → Fin 3 → List (Fin 3)
  | 0, _ => []
  | k + 1, a => a :: alternatingRun k (flipUnit a)

private def partSegment (p : ℕ × ℕ) : List (Fin 3) :=
  alternatingRun (p.1 - 2) (if p.2 = 3 then 1 else 0)

private def segmentPart (s : List (Fin 3)) : ℕ × ℕ :=
  (s.length + 2, if s.head?.getD 0 = 1 then 3 else 2)

private theorem val_lt_two {a : Fin 3} (ha : a ≠ 2) : a.val < 2 := by
  have hne : a.val ≠ 2 := fun h => ha (Fin.ext h)
  have := a.isLt
  omega

private theorem unit_eq {a : Fin 3} (ha : a ≠ 2) : a = 0 ∨ a = 1 := by
  have hlt := val_lt_two ha
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem flipUnit_ne_two (a : Fin 3) : flipUnit a ≠ 2 := by
  unfold flipUnit
  split <;> decide

private theorem ne_flipUnit (a : Fin 3) : a ≠ flipUnit a := by
  by_cases ha : a = 1
  · subst a
    decide
  · simpa only [flipUnit, ite_eq_right ha] using ha

private theorem flipUnit_eq_of_adjacent {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2)
    (hab : adjacent a b) : flipUnit a = b := by
  rcases hab with h | h | h
  · exact (Nat.not_le_of_lt (val_lt_two ha) h).elim
  · exact (Nat.not_le_of_lt (val_lt_two hb) h).elim
  · rcases unit_eq ha with rfl | rfl <;> rcases unit_eq hb with rfl | rfl
    all_goals first | rfl | exact (h rfl).elim

private theorem alternatingRun_length (k : ℕ) (a : Fin 3) :
    (alternatingRun k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [alternatingRun, ih]

private theorem two_not_mem_run (k : ℕ) {a : Fin 3} (ha : a ≠ 2) :
    2 ∉ alternatingRun k a := by
  induction k generalizing a with
  | zero => simp [alternatingRun]
  | succ k ih =>
    simpa only [alternatingRun, List.mem_cons, not_or] using
      And.intro ha.symm (ih (flipUnit_ne_two a))

private theorem alternatingRun_chain (k : ℕ) (a : Fin 3) :
    (alternatingRun k a).IsChain adjacent := by
  induction k generalizing a with
  | zero => exact .nil
  | succ k ih =>
    change (a :: alternatingRun k (flipUnit a)).IsChain adjacent
    apply (ih _).cons
    cases k with
    | zero => simp [alternatingRun]
    | succ k =>
      intro b hb
      have h : flipUnit a = b := by simpa [alternatingRun] using hb
      exact Or.inr (Or.inr (h ▸ ne_flipUnit a))

private theorem alternatingRun_of_isChain {s : List (Fin 3)} (hfree : 2 ∉ s)
    (hchain : s.IsChain adjacent) : alternatingRun s.length (s.head?.getD 0) = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.mem_cons, not_or] at hfree
    obtain ⟨ha, hs⟩ := hfree
    cases s with
    | nil => rfl
    | cons b s =>
      have hb : b ≠ 2 := fun h => hs (List.mem_cons.mpr (.inl h.symm))
      have hflip := flipUnit_eq_of_adjacent (fun h => ha h.symm) hb hchain.rel
      change a :: alternatingRun (b :: s).length (flipUnit a) = a :: b :: s
      rw [hflip]
      exact congrArg (a :: ·) (ih hs hchain.tail)

private theorem partSegment_length_add_two {p : ℕ × ℕ} (hp : ValidPart p) :
    (partSegment p).length + 2 = p.1 := by
  simp only [partSegment, alternatingRun_length]
  obtain ⟨_, hle, hc | hc⟩ := hp <;> omega

private theorem segmentPart_valid (s : List (Fin 3)) : ValidPart (segmentPart s) := by
  cases s with
  | nil => decide
  | cons a s =>
    simp only [ValidPart, segmentPart, List.head?_cons, Option.getD_some, List.length_cons]
    by_cases h : a = 1 <;> simp [h]

private theorem segmentPart_partSegment {p : ℕ × ℕ} (hp : ValidPart p) :
    segmentPart (partSegment p) = p := by
  apply Prod.ext (partSegment_length_add_two hp)
  obtain ⟨_, hle, hc | hc⟩ := hp
  · cases hk : p.1 - 2 <;> simp [segmentPart, partSegment, hc, hk, alternatingRun]
  · cases hk : p.1 - 2 with
    | zero => omega
    | succ k => simp [segmentPart, partSegment, hc, hk, alternatingRun]

private theorem partSegment_segmentPart {s : List (Fin 3)} (hfree : 2 ∉ s)
    (hchain : s.IsChain adjacent) : partSegment (segmentPart s) = s := by
  have hhead : (if (segmentPart s).2 = 3 then (1 : Fin 3) else 0) = s.head?.getD 0 := by
    cases s with
    | nil => decide
    | cons a s =>
      have ha : a ≠ 2 := fun h => hfree (List.mem_cons.mpr (.inl h.symm))
      rcases unit_eq ha with rfl | rfl <;> rfl
  change alternatingRun (s.length + 2 - 2) _ = s
  rw [Nat.add_sub_cancel, hhead]
  exact alternatingRun_of_isChain hfree hchain

private theorem two_not_mem_of_mem_split {w s : List (Fin 3)} (hs : s ∈ w.splitOn 2) :
    2 ∉ s := by
  induction w generalizing s with
  | nil =>
    simp at hs
    subst s
    simp
  | cons a w ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead] at hs
    by_cases ha : a = 2
    · simp only [ha, beq_self_eq_true, ite_true] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp
      · exact ih hs
    · simp only [beq_iff_eq, ha, ite_false] at hs
      obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil (2 : Fin 3) w)
      rw [ht, List.modifyHead_cons] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp only [List.mem_cons, not_or]
        exact ⟨fun h => ha h.symm, ih (by simp [ht])⟩
      · exact ih (by simp [ht, hs])

private theorem adjacent_two_left (a : Fin 3) : adjacent 2 a := Or.inl (by decide)

private theorem adjacent_two_right (a : Fin 3) : adjacent a 2 := Or.inr (Or.inl (by decide))

private theorem chain_intercalate (segs : List (List (Fin 3))) :
    ([2].intercalate segs).IsChain adjacent ↔ ∀ s ∈ segs, s.IsChain adjacent := by
  induction segs with
  | nil => simp
  | cons s ss ih =>
    cases ss with
    | nil => simp
    | cons t ts =>
      rw [List.intercalate_cons_cons, List.append_assoc, List.singleton_append,
        List.isChain_split, List.forall_mem_cons]
      have hleft : (s ++ [2]).IsChain adjacent ↔ s.IsChain adjacent := by
        simp [List.isChain_append, adjacent_two_right]
      have hright : (2 :: [2].intercalate (t :: ts)).IsChain adjacent ↔
          ([2].intercalate (t :: ts)).IsChain adjacent := by
        rw [List.isChain_cons]
        simp [adjacent_two_left]
      rw [hleft, hright, ih]

private theorem chain_of_mem_split {w s : List (Fin 3)} (hw : w.IsChain adjacent)
    (hs : s ∈ w.splitOn 2) : s.IsChain adjacent := by
  have h : ([2].intercalate (w.splitOn 2)).IsChain adjacent := by
    simpa only [List.intercalate_splitOn]
  exact (chain_intercalate _).mp h s hs

private theorem weight_eq_length {s : List (Fin 3)} (h : 2 ∉ s) : weight s = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨ha, hs⟩ := h
    change (if a.val < 2 then 1 else 2) + weight s = s.length + 1
    rw [ite_eq_left (val_lt_two fun h => ha h.symm), ih hs, Nat.add_comm]

private theorem weight_append (s t : List (Fin 3)) : weight (s ++ t) = weight s + weight t := by
  simp only [weight, List.map_append, List.sum_append]

-- The separators contribute two per run except for the last run.
private theorem weight_intercalate {segs : List (List (Fin 3))} (hne : segs ≠ [])
    (hfree : ∀ s ∈ segs, 2 ∉ s) :
    weight ([2].intercalate segs) + 2 = (segs.map (fun s => s.length + 2)).sum := by
  induction segs with
  | nil => exact (hne rfl).elim
  | cons s ss ih =>
    have hs := weight_eq_length (hfree s (by simp))
    cases ss with
    | nil => simpa using hs
    | cons t ts =>
      have ht := ih (by simp) (fun u hu => hfree u (List.mem_cons_of_mem _ hu))
      rw [List.intercalate_cons_cons, List.map_cons, List.sum_cons, weight_append, weight_append,
        hs]
      change s.length + 2 + weight ([2].intercalate (t :: ts)) + 2 = _
      omega

private theorem parts_ne_nil {n : ℕ} (c : ColorCompAllowed 2 (n + 2)) : c.val ≠ [] := by
  intro h
  have := c.property.2
  simp [h] at this

private theorem two_not_mem_partSegment (p : ℕ × ℕ) : 2 ∉ partSegment p := by
  unfold partSegment
  apply two_not_mem_run
  split <;> decide

private def joinParts {n : ℕ} (c : ColorCompAllowed 2 (n + 2)) : TwoTypeComp n := by
  let segs := c.val.map partSegment
  have hne : segs ≠ [] := by simpa [segs] using parts_ne_nil c
  have hfree : ∀ s ∈ segs, 2 ∉ s := by
    simp only [segs, List.forall_mem_map]
    exact fun p _ => two_not_mem_partSegment p
  refine ⟨[2].intercalate segs, ?_, (chain_intercalate _).mpr ?_⟩
  · have hw := weight_intercalate hne hfree
    have hsum : (segs.map (fun s => s.length + 2)).sum = n + 2 := by
      rw [← c.property.2]
      dsimp only [segs]
      rw [List.map_map]
      congr 1
      exact List.map_congr_left (fun p hp => partSegment_length_add_two (c.property.1 p hp))
    change weight ([2].intercalate segs) = n
    omega
  · simp only [segs, List.forall_mem_map]
    exact fun p _ => alternatingRun_chain _ _

private def splitParts {n : ℕ} (w : TwoTypeComp n) : ColorCompAllowed 2 (n + 2) := by
  refine ⟨(w.val.splitOn 2).map segmentPart, ?_, ?_⟩
  · simp only [List.forall_mem_map]
    exact fun s _ => segmentPart_valid s
  · have hw := weight_intercalate (List.splitOn_ne_nil 2 w.val)
      (fun _ hs => two_not_mem_of_mem_split hs)
    rw [List.intercalate_splitOn] at hw
    simpa only [List.map_map, Function.comp_def, segmentPart] using
      hw.symm.trans (congrArg (· + 2) w.property.1)

private def twoTypeEquiv (n : ℕ) : ColorCompAllowed 2 (n + 2) ≃ TwoTypeComp n where
  toFun := joinParts
  invFun := splitParts
  left_inv c := by
    apply Subtype.ext
    change (([2].intercalate (c.val.map partSegment)).splitOn 2).map segmentPart = c.val
    rw [List.splitOn_intercalate 2 ?_ (by simpa using parts_ne_nil c), List.map_map]
    · simpa only [List.map_id] using
        (List.map_congr_left (f := segmentPart ∘ partSegment) (g := id)
          fun p hp => segmentPart_partSegment (c.property.1 p hp))
    · simp only [List.forall_mem_map]
      exact fun p _ => two_not_mem_partSegment p
  right_inv w := by
    apply Subtype.ext
    change [2].intercalate (((w.val.splitOn 2).map segmentPart).map partSegment) = w.val
    rw [List.map_map]
    calc
      _ = [2].intercalate (w.val.splitOn 2) := by
        congr 1
        simpa only [List.map_id] using
          (List.map_congr_left (f := partSegment ∘ segmentPart) (g := id) fun _ hs =>
            partSegment_segmentPart (two_not_mem_of_mem_split hs)
              (chain_of_mem_split w.property.2 hs))
      _ = w.val := List.intercalate_splitOn 2

/-- **n-color compositions with colors 2, 3 and compositions with two kinds of 1.** For every
natural number $n$, there is a bijection between $\mathrm{CCo}_{2,3}(n+2)$, the $n$-color
compositions of $n+2$ using only the colors $2$ and $3$, and the compositions of $n$ whose parts
are $2$ or one of two types of part $1$, with no two adjacent parts $1$ of the same type.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 5. -/
theorem nonempty_equiv_colorCompAllowed_two_twoTypeComp
    (n : ℕ) :
    Nonempty (ColorCompAllowed 2 (n + 2) ≃ TwoTypeComp n) :=
  ⟨twoTypeEquiv n⟩

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

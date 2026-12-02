/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SlowANim
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Slow {1, 2}-Nim on five stacks

On five stacks listed in nondecreasing order, the P-positions of Slow $\{1,2\}$-Nim have
parity patterns EEEEE, EEOOO, OOEEO or OOOOE. Sorting a follower of a sorted position still
gives a legal follower: sorting is monotone for coordinatewise bounds and preserves the sum.
Among sorted moves, parity and legality can be checked from the smallest height and the
four successive gaps, each classified as zero, positive odd or positive even.

## References

* Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow$A$-Nim*, INTEGERS 26 (2026), Article G3, pp. 1–25, Theorem 3(3) (pp. 6–7).
  https://math.colgate.edu/~integers/aag3/aag3.pdf
* The verification by stability and absorption uses `IsPPositionSet.eq`, as in
  `slowANim_one_two_four_isP_iff` in `MathlibExt.GameTheory.SlowANimFourStacks`.
-/

namespace MetaMathlibExt

private def fivePattern (p : Fin 5 → ℕ) : Prop :=
  (∀ i, p i % 2 = 0) ∨
  (p 0 % 2 = 0 ∧ p 1 % 2 = 0 ∧ p 2 % 2 = 1 ∧ p 3 % 2 = 1 ∧ p 4 % 2 = 1) ∨
  (p 0 % 2 = 1 ∧ p 1 % 2 = 1 ∧ p 2 % 2 = 0 ∧ p 3 % 2 = 0 ∧ p 4 % 2 = 1) ∨
  (p 0 % 2 = 1 ∧ p 1 % 2 = 1 ∧ p 2 % 2 = 1 ∧ p 3 % 2 = 1 ∧ p 4 % 2 = 0)

private instance (p : Fin 5 → ℕ) : Decidable (fivePattern p) := by
  unfold fivePattern
  infer_instance

private theorem fivePattern_congr {p q : Fin 5 → ℕ} (h : ∀ i, p i % 2 = q i % 2) :
    fivePattern p ↔ fivePattern q := by simp only [fivePattern, h]

private def heights (g : Fin 5 → ℕ) : Fin 5 → ℕ :=
  ![g 0, g 0 + g 1, g 0 + g 1 + g 2, g 0 + g 1 + g 2 + g 3, g 0 + g 1 + g 2 + g 3 + g 4]

private theorem heights_succ (g : Fin 5 → ℕ) (i : Fin 4) :
    heights g i.succ = heights g i.castSucc + g i.succ := by
  fin_cases i <;> rfl

private theorem exists_heights {p : Fin 5 → ℕ} (hp : Monotone p) : ∃ g, heights g = p := by
  refine ⟨![p 0, p 1 - p 0, p 2 - p 1, p 3 - p 2, p 4 - p 3], ?_⟩
  have h01 := hp (show (0 : Fin 5) ≤ 1 by decide)
  have h12 := hp (show (1 : Fin 5) ≤ 2 by decide)
  have h23 := hp (show (2 : Fin 5) ≤ 3 by decide)
  have h34 := hp (show (3 : Fin 5) ≤ 4 by decide)
  funext i
  fin_cases i <;> simp [heights] <;> omega

private def afterMask (p : Fin 5 → ℕ) (d : Fin 5 → Fin 2) : Fin 5 → ℕ :=
  fun i => p i - (d i).val

-- `d` never removes a token from an empty stack. When two heights are equal, the only
-- forbidden adjacent mask is to decrement the later stack without decrementing the earlier one.
private def validMask (g : Fin 5 → ℕ) (d : Fin 5 → Fin 2) : Prop :=
  (∀ i, (d i).val ≤ heights g i) ∧
  (∀ i : Fin 4, (d i.succ).val ≤ (d i.castSucc).val + g i.succ) ∧
  1 ≤ ∑ i, (d i).val ∧ (∑ i, (d i).val) ≤ 2

private instance (g : Fin 5 → ℕ) (d : Fin 5 → Fin 2) : Decidable (validMask g d) := by
  unfold validMask
  infer_instance

private theorem validMask_iff {g : Fin 5 → ℕ} {d : Fin 5 → Fin 2} :
    validMask g d ↔ (∀ i, (d i).val ≤ heights g i) ∧
      Monotone (afterMask (heights g) d) ∧ 1 ≤ ∑ i, (d i).val ∧ (∑ i, (d i).val) ≤ 2 := by
  unfold validMask
  rw [Fin.monotone_iff_le_succ]
  refine and_congr_right fun h => and_congr_left fun _ => forall_congr' fun i => ?_
  have h₁ := h i.castSucc
  have h₂ := h i.succ
  simp only [afterMask]
  rw [heights_succ] at h₂ ⊢
  omega

private theorem sum_afterMask_add {p : Fin 5 → ℕ} {d : Fin 5 → Fin 2}
    (hd : ∀ i, (d i).val ≤ p i) :
    (∑ i, afterMask p d i) + (∑ i, (d i).val) = ∑ i, p i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hd i)

private theorem validMask_move {g : Fin 5 → ℕ} {d : Fin 5 → Fin 2} (h : validMask g d) :
    afterMask (heights g) d ∈ slowANimMoves {1, 2} (heights g) := by
  obtain ⟨hle, _, hlow, hhigh⟩ := validMask_iff.mp h
  apply mem_slowANimMoves_one_two_iff.mpr
  have hsum := sum_afterMask_add hle
  refine ⟨fun i => ?_, by omega, by omega⟩
  have hd := (d i).isLt
  simp only [afterMask]
  omega

private theorem exists_validMask {g q : Fin 5 → ℕ} (hq : Monotone q)
    (h : q ∈ slowANimMoves {1, 2} (heights g)) :
    ∃ d, validMask g d ∧ afterMask (heights g) d = q := by
  obtain ⟨hle, hlow, hhigh⟩ := mem_slowANimMoves_one_two_iff.mp h
  let d (i : Fin 5) : Fin 2 := ⟨heights g i - q i, by have := hle i; omega⟩
  have hd (i) : (d i).val ≤ heights g i := Nat.sub_le ..
  have heq : afterMask (heights g) d = q :=
    funext fun i => Nat.sub_sub_self (hle i).1
  have hsum := sum_afterMask_add hd
  rw [heq] at hsum
  exact ⟨d, validMask_iff.mpr ⟨hd, heq ▸ hq, by omega, by omega⟩, heq⟩

private def compressGap (g : ℕ) : Fin 3 :=
  if g = 0 then 0 else if g % 2 = 1 then 1 else 2

private theorem compressGap_spec (g : ℕ) :
    ((compressGap g).val = 0 ↔ g = 0) ∧ (compressGap g).val % 2 = g % 2 := by
  unfold compressGap
  split_ifs <;> omega

private theorem heights_compressed (g : Fin 5 → ℕ) (i : Fin 5) :
    let c := fun j => (compressGap (g j)).val
    (heights c i = 0 ↔ heights g i = 0) ∧ heights c i % 2 = heights g i % 2 := by
  dsimp only
  have h0 := compressGap_spec (g 0)
  have h1 := compressGap_spec (g 1)
  have h2 := compressGap_spec (g 2)
  have h3 := compressGap_spec (g 3)
  have h4 := compressGap_spec (g 4)
  fin_cases i <;> simp [heights] <;> omega

private theorem validMask_compressed (g : Fin 5 → ℕ) (d : Fin 5 → Fin 2) :
    validMask (fun i => (compressGap (g i)).val) d ↔ validMask g d := by
  have hbound (i : Fin 5) :
      (d i).val ≤ heights (fun j => (compressGap (g j)).val) i ↔ (d i).val ≤ heights g i := by
    have h := (heights_compressed g i).1
    have hd := (d i).isLt
    omega
  have hgap (i : Fin 4) :
      (d i.succ).val ≤ (d i.castSucc).val + (compressGap (g i.succ)).val ↔
        (d i.succ).val ≤ (d i.castSucc).val + g i.succ := by
    have h := (compressGap_spec (g i.succ)).1
    have hs := (d i.succ).isLt
    have hc := (d i.castSucc).isLt
    omega
  simp only [validMask, hbound, hgap]

private theorem afterMask_compressed {g : Fin 5 → ℕ} {d : Fin 5 → Fin 2}
    (hd : validMask g d) :
    fivePattern (afterMask (heights (fun i => (compressGap (g i)).val)) d) ↔
      fivePattern (afterMask (heights g) d) := by
  have hc := (validMask_compressed g d).mpr hd
  apply fivePattern_congr
  intro i
  have h₁ := hc.1 i
  have h₂ := hd.1 i
  have h := (heights_compressed g i).2
  simp only [afterMask]
  omega

-- This finite certificate is over gap classes and binary decrement masks, not games.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
-- Kernel evaluation checks 243 gap vectors against up to 32 masks each.
private theorem compressed_kernel : ∀ c : Fin 5 → Fin 3,
    let g := fun i => (c i).val
    (fivePattern (heights g) → ∀ d, validMask g d → ¬ fivePattern (afterMask (heights g) d)) ∧
    (¬ fivePattern (heights g) → ∃ d, validMask g d ∧ fivePattern (afterMask (heights g) d)) := by
  decide +kernel

private theorem mask_kernel (g : Fin 5 → ℕ) :
    (fivePattern (heights g) → ∀ d, validMask g d → ¬ fivePattern (afterMask (heights g) d)) ∧
    (¬ fivePattern (heights g) → ∃ d, validMask g d ∧ fivePattern (afterMask (heights g) d)) := by
  have h := compressed_kernel (compressGap ∘ g)
  have hp := fivePattern_congr (fun i => (heights_compressed g i).2)
  constructor
  · intro hg d hd hq
    exact h.1 (hp.mpr hg) d ((validMask_compressed g d).mpr hd) ((afterMask_compressed hd).mpr hq)
  · intro hg
    obtain ⟨d, hd, hq⟩ := h.2 (fun h => hg (hp.mp h))
    have hd' := (validMask_compressed g d).mp hd
    exact ⟨d, hd', (afterMask_compressed hd').mp hq⟩

private def sortedPosition {n : ℕ} (p : Fin n → ℕ) : Fin n → ℕ := p ∘ Tuple.sort p

private theorem sortedPosition_le {n : ℕ} {p q : Fin n → ℕ} (h : ∀ i, p i ≤ q i) :
    ∀ i, sortedPosition p i ≤ sortedPosition q i := by
  intro i
  let t := sortedPosition q i
  have hcard (a : Fin n → ℕ) :
      (Finset.univ.filter fun j => sortedPosition a j ≤ t).card =
        (Finset.univ.filter fun j => a j ≤ t).card := by
    rw [← Finset.card_map (Tuple.sort a).toEmbedding]
    congr 1
    ext j
    rw [Finset.mem_map_equiv]
    exact ⟨fun hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [sortedPosition, Function.comp_apply, Equiv.apply_symm_apply] using
        (Finset.mem_filter.mp hj).2⟩, fun hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [sortedPosition, Function.comp_apply, Equiv.apply_symm_apply] using
        (Finset.mem_filter.mp hj).2⟩⟩
  apply (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort p)).mp
  change (i : ℕ) < (Finset.univ.filter fun j => sortedPosition p j ≤ t).card
  rw [hcard p]
  have hq := (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort q)).mpr
    (show sortedPosition q i ≤ t from le_rfl)
  change (i : ℕ) < (Finset.univ.filter fun j => sortedPosition q j ≤ t).card at hq
  rw [hcard q] at hq
  apply hq.trans_le (Finset.card_le_card ?_)
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, (h j).trans hj.2⟩

private theorem sortedPosition_add_one {n : ℕ} (q : Fin n → ℕ) :
    sortedPosition (fun i => q i + 1) = fun i => sortedPosition q i + 1 := by
  apply Tuple.unique_monotone (σ := Tuple.sort (fun i => q i + 1)) (τ := Tuple.sort q)
  · exact Tuple.monotone_sort _
  · exact fun _ _ h => Nat.add_le_add_right (Tuple.monotone_sort q h) 1

private theorem sortedPosition_move {p q : Fin 5 → ℕ} (h : q ∈ slowANimMoves {1, 2} p) :
    sortedPosition q ∈ slowANimMoves {1, 2} (sortedPosition p) := by
  obtain ⟨hcoord, hlo, hhi⟩ := mem_slowANimMoves_one_two_iff.mp h
  have hsum (a : Fin 5 → ℕ) : (∑ i, sortedPosition a i) = ∑ i, a i :=
    Equiv.sum_comp (Tuple.sort a) a
  have hu := sortedPosition_le fun i => (hcoord i).2
  rw [sortedPosition_add_one] at hu
  exact mem_slowANimMoves_one_two_iff.mpr ⟨fun i => ⟨sortedPosition_le (fun j => (hcoord j).1) i,
    hu i⟩, by simpa only [hsum] using hlo, by simpa only [hsum] using hhi⟩

private theorem fiveStack_kernel :
    IsPPositionSet (fun (p q : Fin 5 → ℕ) => q ∈ (slowANimGame 5 {1, 2}).moves p)
      {p | fivePattern (sortedPosition p)} := by
  constructor
  · intro p q hp hm hq
    have hsorted := sortedPosition_move hm
    obtain ⟨g, hg⟩ : ∃ g, heights g = sortedPosition p := exists_heights (Tuple.monotone_sort p)
    rw [← hg] at hsorted
    obtain ⟨d, hd, heq⟩ := exists_validMask (Tuple.monotone_sort q) hsorted
    have hp' : fivePattern (heights g) := by rw [hg]; exact hp
    have hq' : fivePattern (afterMask (heights g) d) := by rw [heq]; exact hq
    exact (mask_kernel g).1 hp' d hd hq'
  · intro p hp
    obtain ⟨g, hg⟩ : ∃ g, heights g = sortedPosition p := exists_heights (Tuple.monotone_sort p)
    have hbad : ¬ fivePattern (heights g) := by rw [hg]; exact hp
    obtain ⟨d, hd, hq⟩ := (mask_kernel g).2 hbad
    let r := afterMask (heights g) d
    have hrmono : Monotone r := (validMask_iff.mp hd).2.1
    have hr : r ∈ slowANimMoves {1, 2} (heights g) := validMask_move hd
    rw [hg] at hr
    let e := Tuple.sort p
    let q := r ∘ e.symm
    have hcomp : q ∘ e = r := by funext i; simp [q]
    have hsortq : sortedPosition q = r :=
      (Tuple.unique_monotone (Tuple.monotone_sort q) (show Monotone (q ∘ e) by rwa [hcomp])).trans
        hcomp
    refine ⟨q, mem_slowANimGame_moves_one_two_iff.mpr ?_, ?_⟩
    · obtain ⟨hcoord, hlo, hhi⟩ := mem_slowANimMoves_one_two_iff.mp hr
      have hsp : (∑ i, sortedPosition p i) = ∑ i, p i := Equiv.sum_comp e p
      have hsq : (∑ i, q i) = ∑ i, r i := Equiv.sum_comp e.symm r
      refine ⟨fun i => ?_, by simpa only [hsq, hsp] using hlo, by simpa only [hsq, hsp] using hhi⟩
      have hi := hcoord (e.symm i)
      change q i ≤ p (e (e.symm i)) ∧ p (e (e.symm i)) ≤ q i + 1 at hi
      simpa only [Equiv.apply_symm_apply] using hi
    · change fivePattern (sortedPosition q)
      rw [hsortq]
      exact hq

/-- **P-positions of Slow A-Nim with A = {1, 2} on five stacks.** Let $A = \{1, 2\}$ and let
$p = (p_1, \dots, p_5)$ be a position of Slow$A$-Nim on five stacks in canonical form, that is,
$p_1 \le p_2 \le \dots \le p_5$. Then $p$ is a P-position if and only if all five stacks are
even, or $p_1, p_2$ are even and $p_3, p_4, p_5$ are odd, or $p_1, p_2, p_5$ are odd and
$p_3, p_4$ are even, or $p_1, p_2, p_3, p_4$ are odd and $p_5$ is even.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 3. -/
public theorem slowANim_one_two_five_isP_iff (p : Fin 5 → ℕ) (hp : Monotone p) :
    SpragueGrundy.IsP (slowANimGame 5 {1, 2}) p ↔
      (∀ i, Even (p i)) ∨
      (Even (p 0) ∧ Even (p 1) ∧ Odd (p 2) ∧ Odd (p 3) ∧ Odd (p 4)) ∨
      (Odd (p 0) ∧ Odd (p 1) ∧ Even (p 2) ∧ Even (p 3) ∧ Odd (p 4)) ∨
      (Odd (p 0) ∧ Odd (p 1) ∧ Odd (p 2) ∧ Odd (p 3) ∧ Even (p 4)) := by
  have h := Set.ext_iff.mp ((slowANimIsP_one_two_isPPositionSet 5).eq
    (SpragueGrundy.wfRel (slowANimGame 5 {1, 2})) fiveStack_kernel) p
  change SlowANimIsP {1, 2} p ↔ fivePattern (sortedPosition p) at h
  have hs : sortedPosition p = p := by
    simp [sortedPosition, Tuple.sort_eq_refl_iff_monotone.mpr hp]
  exact slowANimIsP_iff.symm.trans (by
    simpa only [hs, fivePattern, Nat.even_iff, Nat.odd_iff] using h)

end MetaMathlibExt

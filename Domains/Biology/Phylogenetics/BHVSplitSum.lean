/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SampleSplits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Displacement toward a split in BHV tree space

For a thick split, subtract the Euclidean norm of the incompatible coordinates from
its length. Motion toward the split first contracts those coordinates radially, then
grows the chosen coordinate. This increases the signed coordinate at unit speed.

The proof works directly with the infimum over segmented paths. It does not require
existence of a minimizing geodesic, a log map or a curvature assumption.
-/

@[expose] public section

namespace WantedExt.Biology.SplitSumWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
open Finset

noncomputable section

variable {n : ℕ}

private def lengths (x y : TreeSpace n) : Set ℝ :=
  {L | ∃ (k : ℕ) (p : Fin (k + 1) → TreeSpace n), p 0 = x ∧ p (Fin.last k) = y ∧
    (∀ i : Fin k, SameOrthant (p i.castSucc) (p i.succ)) ∧
      L = ∑ i : Fin k, segmentLength (p i.castSucc) (p i.succ)}

private lemma step {x y z : TreeSpace n} {l : ℝ} (h : SameOrthant x y) (hl : l ∈ lengths y z) :
    segmentLength x y + l ∈ lengths x z := by
  obtain ⟨k, p, rfl, rfl, hp, rfl⟩ := hl
  let q : Fin (k + 1 + 1) → TreeSpace n := Fin.cons x p
  have q0 : q 0 = x := Fin.cons_zero _ _
  have qs (j : Fin (k + 1)) : q j.succ = p j := Fin.cons_succ _ _ _
  refine ⟨k + 1, q, q0, qs (Fin.last k), ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simpa only [Fin.castSucc_zero, q0, qs] using h
    | succ j => simpa only [← Fin.succ_castSucc, qs] using hp j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, q0, qs, ← Fin.succ_castSucc]

private lemma trivialPath (x : TreeSpace n) : 0 ∈ lengths x x :=
  ⟨0, fun _ => x, rfl, rfl, fun i => Fin.elim0 i, by simp⟩

private lemma lengthsNonempty (x y : TreeSpace n) : (lengths x y).Nonempty := by
  let o : TreeSpace n := ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim,
    fun _ _ h => (lt_irrefl _ h).elim⟩
  have xo : SameOrthant x o := by
    intro a b ha hb
    exact x.2.2.2 a b (ha.resolve_right (lt_irrefl _)) (hb.resolve_right (lt_irrefl _))
  have oy : SameOrthant o y := by
    intro a b ha hb
    exact y.2.2.2 a b (ha.resolve_left (lt_irrefl _)) (hb.resolve_left (lt_irrefl _))
  exact ⟨_, step xo (step oy (trivialPath y))⟩

private lemma pathNonneg (x y : TreeSpace n) : 0 ∈ lowerBounds (lengths x y) := by
  rintro _ ⟨k, p, _, _, _, rfl⟩
  exact sum_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma distNonneg (x y : TreeSpace n) : 0 ≤ bhvDist x y :=
  le_csInf (lengthsNonempty x y) (pathNonneg x y)

private lemma prepend {x y : TreeSpace n} (h : SameOrthant x y) (z : TreeSpace n) :
    bhvDist x z ≤ segmentLength x y + bhvDist y z := by
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_csInf (lengthsNonempty y z)
  intro l hl
  rw [sub_le_iff_le_add, add_comm]
  exact csInf_le (show BddBelow (lengths x z) from ⟨0, pathNonneg x z⟩) (step h hl)

private lemma distSelf (x : TreeSpace n) : bhvDist x x = 0 :=
  le_antisymm (csInf_le (show BddBelow (lengths x x) from ⟨0, pathNonneg x x⟩)
    (trivialPath x)) (distNonneg _ _)

private lemma along {x y z : TreeSpace n} {L : ℝ} (h : L ∈ lengths x y) :
    bhvDist x z ≤ L + bhvDist y z := by
  obtain ⟨k, p, rfl, rfl, hp, rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, add_assoc (segmentLength _ _)]
    exact (prepend (hp 0) z).trans (add_le_add_right
      (ih (fun j => p j.succ) (fun j => hp j.succ)) _)

private lemma triangle (x y z : TreeSpace n) : bhvDist x z ≤ bhvDist x y + bhvDist y z := by
  rw [← sub_le_iff_le_add]
  exact le_csInf (lengthsNonempty x y) fun _ h => sub_le_iff_le_add.mpr (along h)

private lemma direct {x y : TreeSpace n} (h : SameOrthant x y) :
    bhvDist x y ≤ segmentLength x y := by simpa [distSelf] using prepend h y

private lemma segSq (x y : TreeSpace n) :
    segmentLength x y ^ 2 = ∑ j, (x.1 j - y.1 j) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

-- The dual estimate is additive along paths: the signed height increments telescope.
private lemma linearBound {u L z w d : ℝ} (hl : 0 < L)
    (h : u ^ 2 ≤ L ^ 2 + 2 * (z * L) * d + (z * L) ^ 2) :
    2 * w * u ≤ L * (1 + z ^ 2 + w ^ 2) + 2 * z * d := by
  apply le_of_mul_le_mul_left _ hl
  linarith only [h, sq_nonneg (u - w * L)]

private lemma linearPath (F : TreeSpace n → ℝ → TreeSpace n) (b : TreeSpace n → ℝ)
    (localBound : ∀ x y, SameOrthant x y → ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      bhvDist (F x t) (F y u) ^ 2 ≤ segmentLength x y ^ 2 +
        2 * (t - u) * (b x - b y) + (t - u) ^ 2)
    {x y : TreeSpace n} {l L z w : ℝ} (hl : l ∈ lengths x y) (hL : l < L)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    2 * w * bhvDist (F x (z * L)) (F y 0) ≤
      L * (1 + z ^ 2 + w ^ 2) + 2 * z * (b x - b y) := by
  have part (a c : TreeSpace n) (hac : SameOrthant a c) (A u : ℝ)
      (ha : segmentLength a c < A) (hu : 0 ≤ u) :
      2 * w * bhvDist (F a (z * (A + u))) (F c (z * u)) ≤
        A * (1 + z ^ 2 + w ^ 2) + 2 * z * (b a - b c) := by
    have h0 : 0 ≤ segmentLength a c := Real.sqrt_nonneg _
    have pa := h0.trans_lt ha
    have h := localBound a c hac (z * (A + u)) (z * u) (by positivity) (by positivity)
    rw [show z * (A + u) - z * u = z * A by ring] at h
    apply linearBound pa
    linarith only [h, (sq_le_sq₀ h0 pa.le).mpr ha.le]
  obtain ⟨k, p, rfl, rfl, hp, rfl⟩ := hl
  induction k generalizing L with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty] at hL
    have h : SameOrthant (p 0) (p 0) := fun a c ha hc =>
      (p 0).2.2.2 a c (ha.elim id id) (hc.elim id id)
    have h' : segmentLength (p 0) (p 0) < L := by simpa [segmentLength] using hL
    simpa only [add_zero, mul_zero, Fin.last_zero] using part _ _ h L 0 h' le_rfl
  | succ k ih =>
    let q : Fin (k + 1) → TreeSpace n := fun j => p j.succ
    let a := segmentLength (p 0) (q 0)
    let c := ∑ j : Fin k, segmentLength (q j.castSucc) (q j.succ)
    rw [Fin.sum_univ_succ] at hL
    change a + c < L at hL
    let U := (L - a + c) / 2
    have hc : c < U := by unfold U; linarith only [hL]
    have ha : a < L - U := by unfold U; linarith only [hL]
    have hu : 0 ≤ U := (show 0 ≤ c from sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hc.le
    have one := part (p 0) (q 0) (hp 0) (L - U) U ha hu
    rw [sub_add_cancel] at one
    have two := ih q (fun j => hp j.succ) hc
    change 2 * w * bhvDist (F (p 0) (z * L)) (F (q (Fin.last k)) 0) ≤
      L * (1 + z ^ 2 + w ^ 2) + 2 * z * (b (p 0) - b (q (Fin.last k)))
    apply (mul_le_mul_of_nonneg_left (triangle _ (F (q 0) (z * U)) _) (by positivity)).trans
    linarith only [one, two]

private lemma globalBound (F : TreeSpace n → ℝ → TreeSpace n) (b : TreeSpace n → ℝ)
    (start : ∀ x, F x 0 = x)
    (localBound : ∀ x y, SameOrthant x y → ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      bhvDist (F x t) (F y u) ^ 2 ≤ segmentLength x y ^ 2 +
        2 * (t - u) * (b x - b y) + (t - u) ^ 2)
    (x y : TreeSpace n) (t : ℝ) (ht : 0 ≤ t) :
    bhvDist (F x t) y ^ 2 ≤ bhvDist x y ^ 2 + 2 * t * (b x - b y) + t ^ 2 := by
  let D := bhvDist (F x t) y
  let R := D ^ 2 - 2 * t * (b x - b y) - t ^ 2
  suffices R ≤ bhvDist x y ^ 2 by unfold R D at this; linarith only [this]
  by_contra! lt
  have bound : Real.sqrt R ≤ bhvDist x y := by
    refine le_csInf (lengthsNonempty x y) ?_
    intro l hl
    by_contra! small
    obtain ⟨L, hL, less⟩ := exists_between small
    have pos : 0 < L := (pathNonneg x y hl).trans_lt hL
    have dn : 0 ≤ D := distNonneg _ _
    have h := linearPath F b localBound hl hL (div_nonneg ht pos.le) (div_nonneg dn pos.le)
    rw [start, div_mul_cancel₀ _ pos.ne'] at h
    change 2 * (D / L) * D ≤ L * (1 + (t / L) ^ 2 + (D / L) ^ 2) +
      2 * (t / L) * (b x - b y) at h
    field_simp at h
    have low : L ^ 2 < R := by
      rw [← Real.sq_sqrt ((sq_nonneg _).trans lt.le)]
      exact (sq_lt_sq₀ pos.le (Real.sqrt_nonneg _)).mpr less
    unfold R at low
    linarith only [h, low]
  exact lt.not_ge (Real.sqrt_le_iff.mp bound).2

section Split

variable (s : Finset (Fin (n + 1)))

private lemma selfCompat : Compatible s s := Or.inr (Or.inl disjoint_compl_right)

private def bad : Finset (Finset (Fin (n + 1))) := by
  classical
  exact univ.filter fun j => ¬ Compatible s j

private def base (x : TreeSpace n) (j : Finset (Fin (n + 1))) : ℝ := by
  classical
  exact if j ≠ s ∧ Compatible s j then x.1 j else 0

private def flat (x y : TreeSpace n) := ∑ j, (base s x j - base s y j) ^ 2

private def radius (x : TreeSpace n) := Real.sqrt (∑ j ∈ bad s, x.1 j ^ 2)

private def height (x : TreeSpace n) := x.1 s - radius s x

private def cross (x y : TreeSpace n) := ∑ j ∈ bad s, x.1 j * y.1 j

private def excess (x y : TreeSpace n) := radius s x * radius s y - cross s x y

private lemma radiusNN (x : TreeSpace n) : 0 ≤ radius s x := Real.sqrt_nonneg _

private lemma radiusSq (x : TreeSpace n) : radius s x ^ 2 = ∑ j ∈ bad s, x.1 j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private lemma excessNN (x y : TreeSpace n) : 0 ≤ excess s x y :=
  sub_nonneg.mpr (Real.sum_mul_le_sqrt_mul_sqrt (bad s) x.1 y.1)

private lemma radiusZero (x : TreeSpace n) :
    radius s x = 0 ↔ ∀ j, 0 < x.1 j → Compatible s j := by
  classical
  constructor
  · intro h j hj
    by_contra nh
    have mem : j ∈ bad s := mem_filter.mpr ⟨mem_univ _, nh⟩
    have hle := single_le_sum (f := fun i => x.1 i ^ 2) (fun _ _ => sq_nonneg _) mem
    rw [← radiusSq, h] at hle
    exact (sq_pos_of_pos hj).not_ge (by simpa using hle)
  · intro h
    have hz : ∑ j ∈ bad s, x.1 j ^ 2 = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have ne := (mem_filter.mp hj).2
      have e := le_antisymm (le_of_not_gt (fun p => ne (h j p))) (x.2.1 j)
      rw [e, zero_pow (by decide : 2 ≠ 0)]
    rw [radius, hz, Real.sqrt_zero]

private lemma exclusive (x : TreeSpace n) : x.1 s * radius s x = 0 := by
  rcases (x.2.1 s).eq_or_lt with e | h
  · rw [← e, zero_mul]
  · rw [(radiusZero s x).mpr (fun j => x.2.2.2 s j h), mul_zero]

private lemma splitEnergy (x y : TreeSpace n) :
    segmentLength x y ^ 2 = flat s x y + (x.1 s - y.1 s) ^ 2 +
      (radius s x ^ 2 + radius s y ^ 2 - 2 * cross s x y) := by
  classical
  have e : (x.1 s - y.1 s) ^ 2 =
      ∑ j : Finset (Fin (n + 1)), if j = s then (x.1 j - y.1 j) ^ 2 else 0 := by simp
  rw [segSq, e, radiusSq, radiusSq, flat, cross, bad, sum_filter, sum_filter, sum_filter,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = s
  · subst j
    simp [base, selfCompat]
  by_cases hc : Compatible s j
  · simp [base, h, hc]
  · simp [base, h, hc]
    ring

private lemma commonEnergy {x y : TreeSpace n} (h : SameOrthant x y) :
    segmentLength x y ^ 2 = flat s x y + (height s x - height s y) ^ 2 +
      2 * excess s x y := by
  have a : x.1 s * radius s y = 0 := by
    rcases (x.2.1 s).eq_or_lt with e | p
    · rw [← e, zero_mul]
    · rw [(radiusZero s y).mpr (fun j q => h s j (.inl p) (.inr q)), mul_zero]
  have b : y.1 s * radius s x = 0 := by
    rcases (y.2.1 s).eq_or_lt with e | p
    · rw [← e, zero_mul]
    · rw [(radiusZero s x).mpr (fun j q => h s j (.inr p) (.inl q)), mul_zero]
  rw [splitEnergy s]
  unfold height excess
  linarith only [a, b, exclusive s x, exclusive s y]

-- The split itself and the incompatible coordinates are never positive together.
-- Shrink the latter to zero before assigning any length to the former.
private def scale (x : TreeSpace n) (t : ℝ) :=
  if t ≤ 0 then 1 else max (radius s x - t) 0 / radius s x

private lemma scaleBounds (x : TreeSpace n) (t : ℝ) :
    0 ≤ scale s x t ∧ scale s x t ≤ 1 := by
  unfold scale
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · rename_i h
    rcases (radiusNN s x).eq_or_lt with e | pos
    · simp [← e]
    · exact ⟨div_nonneg (le_max_right _ _) pos.le,
        (div_le_iff₀ pos).mpr (by rw [one_mul]; exact max_le (by linarith) pos.le)⟩

private def moveCoord (x : TreeSpace n) (t : ℝ) (j : Finset (Fin (n + 1))) : ℝ := by
  classical
  exact if j = s then max (height s x + t) 0
    else if Compatible s j then x.1 j else scale s x t * x.1 j

private lemma oldEdge {x : TreeSpace n} {t : ℝ} {j : Finset (Fin (n + 1))} (ne : j ≠ s)
    (h : 0 < moveCoord s x t j) : 0 < x.1 j := by
  classical
  simp only [moveCoord, ne, ite_false] at h
  split at h
  · exact h
  · exact pos_of_mul_pos_right h (scaleBounds s x t).1

private lemma newEdge {x : TreeSpace n} {t : ℝ} {j : Finset (Fin (n + 1))}
    (p : 0 < moveCoord s x t s) (q : 0 < moveCoord s x t j) : Compatible s j := by
  classical
  by_contra inc
  have ne : j ≠ s := fun e => inc (e.symm ▸ selfCompat s)
  have z := le_antisymm (le_of_not_gt (fun h => inc (x.2.2.2 s j h (oldEdge s ne q)))) (x.2.1 s)
  simp [moveCoord, height, z] at p
  have ht : 0 < t := by linarith [radiusNN s x]
  have le : radius s x - t ≤ 0 := by linarith
  simp [moveCoord, ne, inc, scale, ht.not_ge, max_eq_right le] at q

private def move (hs : IsThick n s) (x : TreeSpace n) (t : ℝ) : TreeSpace n := by
  classical
  refine ⟨moveCoord s x t, ?_, ?_, ?_⟩
  · intro j
    unfold moveCoord
    split
    · exact le_max_right _ _
    · split
      · exact x.2.1 _
      · exact mul_nonneg (scaleBounds s x t).1 (x.2.1 _)
  · intro j hj
    by_cases e : j = s
    · exact e.symm ▸ hs
    · exact x.2.2.1 _ (oldEdge s e hj)
  · intro j k hj hk
    by_cases ej : j = s
    · subst j; exact newEdge s hj hk
    by_cases ek : k = s
    · subst k; exact (newEdge s hk hj).symm
    exact x.2.2.2 _ _ (oldEdge s ej hj) (oldEdge s ek hk)

variable (hs : IsThick n s)

private lemma moveZero (x : TreeSpace n) : move s hs x 0 = x := by
  classical
  apply Subtype.ext
  funext j
  change moveCoord s x 0 j = x.1 j
  by_cases h : j = s
  · subst j
    rcases mul_eq_zero.mp (exclusive s x) with e | e
    · simp [moveCoord, height, e, radiusNN s x]
    · simp [moveCoord, height, e, x.2.1 s]
  · simp [moveCoord, h, scale]

private lemma moveBad (x : TreeSpace n) (t : ℝ) {j : Finset (Fin (n + 1))} (hj : j ∈ bad s) :
    (move s hs x t).1 j = scale s x t * x.1 j := by
  classical
  have h := (mem_filter.mp hj).2
  have ne : j ≠ s := fun e => h (e.symm ▸ selfCompat s)
  simp [move, moveCoord, h, ne]

private lemma moveRadius (x : TreeSpace n) (t : ℝ) :
    radius s (move s hs x t) = scale s x t * radius s x := by
  apply (sq_eq_sq₀ (radiusNN _ _) (mul_nonneg (scaleBounds _ _ _).1 (radiusNN _ _))).mp
  rw [radiusSq, mul_pow, radiusSq, mul_sum]
  exact sum_congr rfl fun j hj => by rw [moveBad s hs x t hj, mul_pow]

private lemma moveHeight (x : TreeSpace n) {t : ℝ} (ht : 0 ≤ t) :
    height s (move s hs x t) = height s x + t := by
  classical
  rcases ht.eq_or_lt with e | p
  · subst t; rw [moveZero, add_zero]
  unfold height
  rw [moveRadius]
  have e : (move s hs x t).1 s = max (height s x + t) 0 := by simp [move, moveCoord]
  rw [e]
  unfold height scale
  rw [ite_eq_right p.not_ge]
  rcases (radiusNN s x).eq_or_lt with h | h
  · rw [← h, mul_zero, sub_zero, sub_zero, max_eq_left (add_nonneg (x.2.1 _) p.le)]
  · rw [div_mul_cancel₀ _ h.ne', (mul_eq_zero.mp (exclusive s x)).resolve_right h.ne']
    rcases le_total t (radius s x) with le | le
    · rw [max_eq_right (by linarith : 0 - radius s x + t ≤ 0), max_eq_left (sub_nonneg.mpr le)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ 0 - radius s x + t), max_eq_right (sub_nonpos.mpr le)]
      ring

private lemma moveExcess (x y : TreeSpace n) (t u : ℝ) :
    excess s (move s hs x t) (move s hs y u) ≤ excess s x y := by
  have e : cross s (move s hs x t) (move s hs y u) = scale s x t * scale s y u * cross s x y := by
    unfold cross
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [moveBad s hs x t hj, moveBad s hs y u hj]
    ring
  calc
    _ = (scale s x t * scale s y u) * excess s x y := by
      unfold excess
      rw [e, moveRadius, moveRadius]
      ring
    _ ≤ _ := mul_le_of_le_one_left (excessNN s x y)
      ((mul_le_of_le_one_left (scaleBounds s y u).1 (scaleBounds s x t).2).trans
        (scaleBounds s y u).2)

private lemma moveBase (x : TreeSpace n) (t : ℝ) : base s (move s hs x t) = base s x := by
  classical
  funext j
  by_cases h : j ≠ s ∧ Compatible s j
  · simp [base, move, moveCoord, h.1, h.2]
  · simp [base, h]

-- After moving the endpoints of one segment, the only possible conflict is with s.
private def Joint (x y : TreeSpace n) : Prop :=
  ∀ i j, i ≠ s → j ≠ s → (0 < x.1 i ∨ 0 < y.1 i) → (0 < x.1 j ∨ 0 < y.1 j) →
    Compatible i j

private lemma facePoint {x y : TreeSpace n} (h : Joint s x y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ m : TreeSpace n, SameOrthant x m ∧ SameOrthant m y ∧ m.1 s = 0 ∧ radius s m = 0 ∧
      ∀ j, base s m j = b * base s x j + a * base s y j := by
  classical
  let f := fun j => b * base s x j + a * base s y j
  have support (j) (p : 0 < f j) :
      (j ≠ s ∧ Compatible s j) ∧ (0 < x.1 j ∨ 0 < y.1 j) := by
    by_cases e : j ≠ s ∧ Compatible s j
    · refine ⟨e, ?_⟩
      simp only [f, base, ite_eq_left e] at p
      by_contra! nonpos
      exact p.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb nonpos.1)
        (mul_nonpos_of_nonneg_of_nonpos ha nonpos.2))
    · simp [f, base, e] at p
  have nn (z : TreeSpace n) (j) : 0 ≤ base s z j := by
    unfold base
    split
    · exact z.2.1 j
    · exact le_rfl
  let m : TreeSpace n := ⟨f, fun j => add_nonneg (mul_nonneg hb (nn x j))
    (mul_nonneg ha (nn y j)), fun j p => (support j p).2.elim (x.2.2.1 j) (y.2.2.1 j),
    fun i j p q => h i j (support i p).1.1 (support j q).1.1 (support i p).2 (support j q).2⟩
  have comp (i j) (p : 0 < x.1 i ∨ 0 < y.1 i) (q : 0 < m.1 j) : Compatible i j := by
    by_cases e : i = s
    · subst i; exact (support j q).1.2
    exact h i j e (support j q).1.1 p (support j q).2
  refine ⟨m, ?_, ?_, ?_, (radiusZero s m).mpr fun j p => (support j p).1.2, ?_⟩
  · rintro i j (p | p) (q | q)
    · exact x.2.2.2 _ _ p q
    · exact comp i j (.inl p) q
    · exact (comp j i (.inl q) p).symm
    · exact m.2.2.2 _ _ p q
  · rintro i j (p | p) (q | q)
    · exact m.2.2.2 _ _ p q
    · exact (comp j i (.inr q) p).symm
    · exact comp i j (.inr p) q
    · exact y.2.2.2 _ _ p q
  · simp [m, f, base]
  · intro j
    by_cases e : j ≠ s ∧ Compatible s j
    · simp [base, e, m, f]
    · simp [base, e]

private lemma flatScale {x y z w : TreeSpace n} (a : ℝ)
    (h : ∀ j, base s x j - base s y j = a * (base s z j - base s w j)) :
    flat s x y = a ^ 2 * flat s z w := by
  unfold flat
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [h, mul_pow]

private lemma faceEnergy {m : TreeSpace n} (ms : m.1 s = 0) (mr : radius s m = 0)
    (x : TreeSpace n) : segmentLength x m ^ 2 = flat s x m + (x.1 s + radius s x) ^ 2 := by
  have zero : cross s x m = 0 := by
    classical
    refine sum_eq_zero fun j hj => ?_
    have h : m.1 j = 0 := le_antisymm (le_of_not_gt (fun p =>
      (mem_filter.mp hj).2 ((radiusZero s m).mp mr j p))) (m.2.1 j)
    rw [h, mul_zero]
  rw [splitEnergy s, zero, mr, ms]
  linarith only [exclusive s x]

private lemma throughFace {x y : TreeSpace n} (h : Joint s x y)
    (pos : 0 < (x.1 s + radius s x) + (y.1 s + radius s y)) :
    bhvDist x y ^ 2 ≤ flat s x y + ((x.1 s + radius s x) + (y.1 s + radius s y)) ^ 2 := by
  let L := (x.1 s + radius s x) + (y.1 s + radius s y)
  let a := (x.1 s + radius s x) / L
  let b := (y.1 s + radius s y) / L
  have ha : 0 ≤ a := div_nonneg (add_nonneg (x.2.1 _) (radiusNN _ _)) pos.le
  have hb : 0 ≤ b := div_nonneg (add_nonneg (y.2.1 _) (radiusNN _ _)) pos.le
  have e : a + b = 1 := by unfold a b; rw [← add_div]; exact div_self pos.ne'
  obtain ⟨m, xm, my, ms, mr, hm⟩ := facePoint s h ha hb
  let R := Real.sqrt (flat s x y + L ^ 2)
  have nf : 0 ≤ flat s x y := sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have r2 : R ^ 2 = flat s x y + L ^ 2 := Real.sq_sqrt (add_nonneg nf (sq_nonneg _))
  have left : segmentLength x m ≤ a * R := by
    apply (sq_le_sq₀ (show 0 ≤ segmentLength x m from Real.sqrt_nonneg _) (mul_nonneg ha hr)).mp
    have f : flat s x m = a ^ 2 * flat s x y := by
      apply flatScale
      intro j
      rw [hm j]
      linarith only [congrArg (fun t => t * base s x j) e]
    have ea : x.1 s + radius s x = a * L := (div_mul_cancel₀ _ pos.ne').symm
    rw [faceEnergy s ms mr, f, ea, mul_pow, mul_pow, r2, mul_add]
  have right : segmentLength m y ≤ b * R := by
    have sym : segmentLength m y = segmentLength y m := by
      unfold segmentLength
      simp only [sub_sq_comm (m.1 _) (y.1 _)]
    rw [sym]
    apply (sq_le_sq₀ (show 0 ≤ segmentLength y m from Real.sqrt_nonneg _) (mul_nonneg hb hr)).mp
    have f : flat s y m = b ^ 2 * flat s x y := by
      rw [← neg_sq b]
      apply flatScale
      intro j
      rw [hm j]
      linarith only [congrArg (fun t => t * base s y j) e]
    have eb : y.1 s + radius s y = b * L := (div_mul_cancel₀ _ pos.ne').symm
    rw [faceEnergy s ms mr, f, eb, mul_pow, mul_pow, r2, mul_add]
  have bound := (prepend xm y).trans (add_le_add left ((direct my).trans right))
  rw [← add_mul, e, one_mul] at bound
  exact ((sq_le_sq₀ (distNonneg _ _) hr).mpr bound).trans_eq r2

private lemma jointEnergy {x y : TreeSpace n} (h : Joint s x y) :
    bhvDist x y ^ 2 ≤ flat s x y + (height s x - height s y) ^ 2 + 2 * excess s x y := by
  by_cases ok : SameOrthant x y
  · rw [← commonEnergy s ok]
    exact (sq_le_sq₀ (distNonneg _ _) (Real.sqrt_nonneg _)).mpr (direct ok)
  have conflict : (0 < x.1 s ∧ 0 < radius s y) ∨ (0 < y.1 s ∧ 0 < radius s x) := by
    by_contra no
    apply ok
    have a : 0 < x.1 s → radius s y = 0 := fun p => le_antisymm
      (le_of_not_gt fun q => no (.inl ⟨p, q⟩)) (radiusNN s y)
    have b : 0 < y.1 s → radius s x = 0 := fun p => le_antisymm
      (le_of_not_gt fun q => no (.inr ⟨p, q⟩)) (radiusNN s x)
    have c (j) (p : 0 < x.1 s ∨ 0 < y.1 s) (q : 0 < x.1 j ∨ 0 < y.1 j) : Compatible s j := by
      rcases p with p | p
      · exact q.elim (x.2.2.2 _ _ p) ((radiusZero s y).mp (a p) j)
      · exact q.elim ((radiusZero s x).mp (b p) j) (y.2.2.2 _ _ p)
    intro i j pi pj
    by_cases ei : i = s
    · subst i; exact c j pi pj
    by_cases ej : j = s
    · subst j; exact (c i pj pi).symm
    exact h i j ei ej pi pj
  have pos : 0 < (x.1 s + radius s x) + (y.1 s + radius s y) := by
    rcases conflict with h' | h' <;>
      linarith [h'.1, radiusNN s x, radiusNN s y, x.2.1 s, y.2.1 s]
  apply (throughFace s h pos).trans
  have e : ((x.1 s + radius s x) + (y.1 s + radius s y)) ^ 2 = (height s x - height s y) ^ 2 := by
    unfold height
    rcases conflict with ⟨a,b⟩ | ⟨a,b⟩
    · rw [(mul_eq_zero.mp (exclusive s x)).resolve_left a.ne',
        (mul_eq_zero.mp (exclusive s y)).resolve_right b.ne']
      ring
    · rw [(mul_eq_zero.mp (exclusive s y)).resolve_left a.ne',
        (mul_eq_zero.mp (exclusive s x)).resolve_right b.ne']
      ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (excessNN s x y))

private lemma moveLocal (x y : TreeSpace n) (h : SameOrthant x y) (t u : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    bhvDist (move s hs x t) (move s hs y u) ^ 2 ≤ segmentLength x y ^ 2 +
      2 * (t - u) * (height s x - height s y) + (t - u) ^ 2 := by
  have h' : Joint s (move s hs x t) (move s hs y u) := by
    intro i j ei ej pi pj
    exact h i j (pi.imp (oldEdge s ei) (oldEdge s ei)) (pj.imp (oldEdge s ej) (oldEdge s ej))
  have f : flat s (move s hs x t) (move s hs y u) = flat s x y := by
    unfold flat
    rw [moveBase, moveBase]
  apply (jointEnergy s h').trans
  rw [f, moveHeight s hs x ht, moveHeight s hs y hu, commonEnergy s h]
  linarith only [moveExcess s hs x y t u]

end Split

open scoped Classical in
/-- **Squared-distance comparison toward a split.** For a thick split `s`, let `b` be
its length minus the Euclidean norm of all incompatible lengths. For every tree `x`
and displacement `t ≥ 0` there is one tree `z` with `b z = b x + t` such that the
stated quadratic bound holds simultaneously for every target tree `y`. The construction
contracts the incompatible block radially before adding length on `s`.

Derived directly from the segmented-path definition of `bhvDist`. -/
theorem bhvDist_sq_shift (s : Finset (Fin (n + 1))) (hs : IsThick n s)
    (x : TreeSpace n) (t : ℝ) (ht : 0 ≤ t) :
    let b := fun w : TreeSpace n => w.1 s -
      Real.sqrt (∑ j : Finset (Fin (n + 1)), if Compatible s j then 0 else w.1 j ^ 2)
    ∃ z : TreeSpace n, b z = b x + t ∧ ∀ y : TreeSpace n,
      bhvDist z y ^ 2 ≤ bhvDist x y ^ 2 + 2 * t * (b x - b y) + t ^ 2 := by
  classical
  intro b
  have eq : b = height s := by
    funext w
    simp [b, height, radius, bad, sum_filter]
  rw [eq]
  exact ⟨move s hs x t, moveHeight s hs x ht, fun y =>
    globalBound (move s hs) (height s) (moveZero s hs) (moveLocal s hs) x y t ht⟩

open scoped Classical in
/-- **Signed split height at an approximate Fréchet mean.** Given a finite sample of
`m` trees, suppose the sum of squared BHV distances at `μ` is at most `ε` above that
at every competitor. For any thick split `s`, write `b` for its length minus the
Euclidean norm of the incompatible lengths. The sum of the observed heights exceeds
`m * b μ` by at most `√(m * ε)`. Repeated observations count separately. At an exact
minimizer the error term vanishes.

Derived by optimizing the common displacement in `bhvDist_sq_shift`. -/
theorem bhvHeight_deficit {m : ℕ} (sample : Fin m → TreeSpace n) (μ : TreeSpace n)
    (ε : ℝ) (hμ : ∀ z : TreeSpace n, ∑ i, bhvDist μ (sample i) ^ 2 ≤
      (∑ i, bhvDist z (sample i) ^ 2) + ε)
    (s : Finset (Fin (n + 1))) (hs : IsThick n s) :
    let b := fun w : TreeSpace n => w.1 s -
      Real.sqrt (∑ j : Finset (Fin (n + 1)), if Compatible s j then 0 else w.1 j ^ 2)
    (∑ i, b (sample i)) - m * b μ ≤ Real.sqrt (m * ε) := by
  classical
  intro b
  by_cases empty : m = 0
  · subst m; simp
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
  let d := (∑ i, b (sample i)) - m * b μ
  by_cases hd : 0 < d
  · let t := d / m
    have ht : 0 < t := div_pos hd hm
    obtain ⟨z, _, bound⟩ := bhvDist_sq_shift s hs μ t ht.le
    have le : ∑ i, bhvDist z (sample i) ^ 2 ≤
        ∑ i, (bhvDist μ (sample i) ^ 2 + 2 * t * (b μ - b (sample i)) + t ^ 2) :=
      Finset.sum_le_sum fun i _ => bound (sample i)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib,
      sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at le
    have quad : 2 * t * d - m * t ^ 2 ≤ ε := by
      unfold d
      linarith only [hμ z, le]
    have td : (m : ℝ) * t = d := mul_div_cancel₀ _ hm.ne'
    apply Real.le_sqrt_of_sq_le
    change d ^ 2 ≤ (m : ℝ) * ε
    calc
      _ = (m : ℝ) * (2 * t * d - m * t ^ 2) := by rw [← td]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left quad hm.le
  · exact (le_of_not_gt hd).trans (Real.sqrt_nonneg _)

end

end WantedExt.Biology.SplitSumWanted

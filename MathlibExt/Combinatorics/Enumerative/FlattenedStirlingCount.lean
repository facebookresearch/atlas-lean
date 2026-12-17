/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingTypeBBijection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingTypeBRuns

/-!
# Counting flattened Stirling permutations

A type B partition is encoded by labelling each positive integer with zero, or with the signed
least absolute value of its block. The minimum of each nonzero pair is assigned a positive label.
-/

namespace MetaMathlibExt

open Finset

private def labels (n : ℕ) :=
  {f : Fin n → ℤ //
    (∀ x, (f x).natAbs ≤ x.val + 1) ∧
    (∀ x y, (f x).natAbs = y.val + 1 → f y = (y.val : ℤ) + 1)}

private abbrev interval (n : ℕ) := Icc (-(n : ℤ)) (n : ℤ)
private abbrev signedPartitions (n : ℕ) :=
  {P : Finpartition (interval n) // IsTypeBSetPartition P}

private def positive {n : ℕ} (x : Fin n) : ℤ := (x.val : ℤ) + 1

private theorem positive_mem {n : ℕ} (x : Fin n) : positive x ∈ interval n := by
  simp only [positive, interval, mem_Icc]
  have := x.isLt
  omega

private theorem neg_mem_interval {n : ℕ} {z : ℤ} : -z ∈ interval n ↔ z ∈ interval n := by
  simp only [interval, mem_Icc]
  omega

private theorem mem_interval_iff {n : ℕ} {z : ℤ} : z ∈ interval n ↔ z.natAbs ≤ n := by
  simp only [interval, mem_Icc]
  omega

private theorem mem_neg_image {s : Finset ℤ} {z : ℤ} :
    z ∈ s.image (fun x => -x) ↔ -z ∈ s := by
  constructor
  · rintro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    simpa using hx
  · intro h
    exact mem_image.mpr ⟨-z, h, neg_neg z⟩

private theorem part_eq_neg_iff {n : ℕ} (P : signedPartitions n) {z : ℤ}
    (hz : z ∈ interval n) {x : ℤ} :
    -x ∈ P.1.part (-z) ↔ x ∈ P.1.part z := by
  rw [IsTypeBSetPartition.part_neg P.2 hz, mem_neg_image, neg_neg]

private def IsAnchor {n : ℕ} (P : signedPartitions n) (z : ℤ) : Prop :=
  z = 0 ∨ (z.natAbs : ℤ) ∈ adlerBlockLabels P.1

private theorem IsAnchor.mem_interval {n : ℕ} {P : signedPartitions n} {z : ℤ}
    (h : IsAnchor P z) : z ∈ interval n := by
  rcases h with rfl | h
  · simp [interval]
  · have := mem_Icc.mp (mem_adlerBlockLabels.mp h).1
    exact mem_interval_iff.mpr (by omega)

private theorem isAnchor_neg {n : ℕ} {P : signedPartitions n} {z : ℤ} :
    IsAnchor P (-z) ↔ IsAnchor P z := by simp [IsAnchor]

private theorem anchor_rep {n : ℕ} {P : signedPartitions n} {z : ℤ} (hz : IsAnchor P z)
    (h : z ≠ 0) : ∃ p ∈ adlerBlockLabels P.1, z = p ∨ z = -p := by
  refine ⟨z.natAbs, hz.resolve_left h, ?_⟩
  omega

private theorem anchor_part_injective {n : ℕ} (P : signedPartitions n) {r s : ℤ}
    (hr : IsAnchor P r) (hs : IsAnchor P s) (he : P.1.part r = P.1.part s) : r = s := by
  have nonzero (p : ℤ) (hp : p ∈ adlerBlockLabels P.1) :
      P.1.part p ≠ P.1.part 0 ∧ P.1.part (-p) ≠ P.1.part 0 := by
    have hpI := mem_Icc_of_mem_adlerBlockLabels hp
    have h0 := P.1.mem_part (a := (0 : ℤ)) (by simp)
    constructor
    · intro he
      exact IsTypeBSetPartition.zero_notMem_part_of_mem_adlerBlockLabels P.2 hp (he ▸ h0)
    · intro he
      have hk : -(0 : ℤ) ∈ P.1.part (-p) := by simp [he]
      exact IsTypeBSetPartition.zero_notMem_part_of_mem_adlerBlockLabels P.2 hp
        ((part_eq_neg_iff P hpI).mp hk)
  by_cases hr0 : r = 0
  · subst r
    by_contra hs0
    obtain ⟨q, hq, h | h⟩ := anchor_rep hs (Ne.symm hs0)
    · exact (nonzero q hq).1 (h ▸ he.symm)
    · exact (nonzero q hq).2 (h ▸ he.symm)
  by_cases hs0 : s = 0
  · subst s
    obtain ⟨p, hp, h | h⟩ := anchor_rep hr hr0
    · exact ((nonzero p hp).1 (h ▸ he)).elim
    · exact ((nonzero p hp).2 (h ▸ he)).elim
  obtain ⟨p, hp, hpr | hpr⟩ := anchor_rep hr hr0 <;>
    obtain ⟨q, hq, hqs | hqs⟩ := anchor_rep hs hs0 <;>
    rw [hpr, hqs] at he ⊢
  · exact eq_of_part_eq_of_mem_adlerBlockLabels hp hq he
  · rw [IsTypeBSetPartition.part_neg P.2 (mem_Icc_of_mem_adlerBlockLabels hq)] at he
    exact (part_ne_neg_part_of_mem_adlerBlockLabels hq hp he).elim
  · rw [IsTypeBSetPartition.part_neg P.2 (mem_Icc_of_mem_adlerBlockLabels hp)] at he
    exact (part_ne_neg_part_of_mem_adlerBlockLabels hp hq he.symm).elim
  · have hpI := neg_mem_interval.mpr (mem_Icc_of_mem_adlerBlockLabels hp)
    have hqI := neg_mem_interval.mpr (mem_Icc_of_mem_adlerBlockLabels hq)
    have h := IsTypeBSetPartition.part_neg P.2 hpI
    rw [neg_neg, he, ← IsTypeBSetPartition.part_neg P.2 hqI, neg_neg] at h
    exact congrArg Neg.neg (eq_of_part_eq_of_mem_adlerBlockLabels hp hq h)

private theorem exists_anchor {n : ℕ} (P : signedPartitions n) {x : ℤ} (hx : x ∈ interval n) :
    ∃! z, IsAnchor P z ∧ x ∈ P.1.part z := by
  have hex : ∃ z, IsAnchor P z ∧ x ∈ P.1.part z := by
    by_cases h : x ∈ P.1.part 0
    · exact ⟨0, Or.inl rfl, h⟩
    obtain ⟨p, hp, hpos | hneg⟩ := IsTypeBSetPartition.exists_mem_adlerBlockLabels P.2 hx h
    · have := (mem_Icc.mp (mem_adlerBlockLabels.mp hp).1).1
      exact ⟨p, Or.inr (by simpa [Int.natAbs_of_nonneg (by omega : 0 ≤ p)] using hp), hpos⟩
    · have := (mem_Icc.mp (mem_adlerBlockLabels.mp hp).1).1
      refine ⟨-p, Or.inr (by simpa [Int.natAbs_of_nonneg (by omega : 0 ≤ p)] using hp), ?_⟩
      simpa using (part_eq_neg_iff P (mem_Icc_of_mem_adlerBlockLabels hp)).mpr hneg
  obtain ⟨z, hz, hzx⟩ := hex
  refine ⟨z, ⟨hz, hzx⟩, ?_⟩
  rintro w ⟨hw, hwx⟩
  exact anchor_part_injective P hw hz
    (P.1.eq_of_mem_parts (P.1.part_mem.mpr hw.mem_interval)
      (P.1.part_mem.mpr hz.mem_interval) hwx hzx)

private noncomputable def anchor {n : ℕ} (P : signedPartitions n) (x : ℤ) : ℤ :=
  if hx : x ∈ interval n then (exists_anchor P hx).exists.choose else 0

private theorem anchor_spec {n : ℕ} (P : signedPartitions n) {x : ℤ} (hx : x ∈ interval n) :
    IsAnchor P (anchor P x) ∧ x ∈ P.1.part (anchor P x) := by
  rw [anchor, dite_eq_left hx]
  exact (exists_anchor P hx).exists.choose_spec

private theorem anchor_eq {n : ℕ} (P : signedPartitions n) {x z : ℤ} (hx : x ∈ interval n)
    (hz : IsAnchor P z) (hm : x ∈ P.1.part z) : anchor P x = z :=
  (exists_anchor P hx).unique (anchor_spec P hx) ⟨hz, hm⟩

private theorem anchor_zero {n : ℕ} (P : signedPartitions n) : anchor P 0 = 0 :=
  anchor_eq P (by simp [interval]) (Or.inl rfl) (P.1.mem_part (by simp [interval]))

private theorem anchor_neg {n : ℕ} (P : signedPartitions n) {x : ℤ} (hx : x ∈ interval n) :
    anchor P (-x) = -anchor P x := by
  obtain ⟨ha, hm⟩ := anchor_spec P hx
  exact anchor_eq P (neg_mem_interval.mpr hx) (isAnchor_neg.mpr ha)
    ((part_eq_neg_iff P ha.mem_interval).mpr hm)

private theorem positive_anchor {n : ℕ} (P : signedPartitions n) {x : ℤ}
    (hx : x ∈ interval n) (h : anchor P x ≠ 0) :
    (↑(anchor P x).natAbs : ℤ) ∈ adlerBlockLabels P.1 :=
  (anchor_spec P hx).1.resolve_left h

private theorem anchor_abs_le {n : ℕ} (P : signedPartitions n) {x : ℤ} (hx : x ∈ interval n) :
    (anchor P x).natAbs ≤ x.natAbs := by
  by_cases h : anchor P x = 0
  · simp [h]
  obtain ⟨p, hp, he | he⟩ := anchor_rep (anchor_spec P hx).1 h
  · have hm := (anchor_spec P hx).2
    rw [he] at hm ⊢
    have hb := (mem_adlerBlockLabels.mp hp).2 x hm
    have hp0 := (mem_Icc.mp (mem_adlerBlockLabels.mp hp).1).1
    have hx0 := IsTypeBSetPartition.zero_notMem_part_of_mem_adlerBlockLabels P.2 hp
    have hne : x ≠ 0 := by rintro rfl; exact hx0 hm
    omega
  · have hm := (anchor_spec P hx).2
    rw [he, IsTypeBSetPartition.part_neg P.2 (mem_Icc_of_mem_adlerBlockLabels hp), mem_neg_image]
      at hm
    rw [he, Int.natAbs_neg]
    have hb := (mem_adlerBlockLabels.mp hp).2 (-x) hm
    have hp0 := (mem_Icc.mp (mem_adlerBlockLabels.mp hp).1).1
    have hx0 := IsTypeBSetPartition.zero_notMem_part_of_mem_adlerBlockLabels P.2 hp
    have hne : x ≠ 0 := by rintro rfl; exact hx0 (by simpa using hm)
    omega

private noncomputable def encode {n : ℕ} (P : signedPartitions n) : labels n := by
  refine ⟨fun x => anchor P (positive x), fun x => ?_, fun x y h => ?_⟩
  · have ha := anchor_abs_le P (positive_mem x)
    have hp : (positive x).natAbs = x.val + 1 := by unfold positive; omega
    exact hp ▸ ha
  · change (anchor P (positive x)).natAbs = _ at h
    have ha : anchor P (positive x) ≠ 0 := by
      intro hz
      simp [hz] at h
    have hl := positive_anchor P (positive_mem x) ha
    rw [h, Nat.cast_add, Nat.cast_one] at hl
    apply anchor_eq P (positive_mem y) _ (P.1.mem_part (positive_mem y))
    right
    have he : ((positive y).natAbs : ℤ) = positive y := by unfold positive; omega
    rwa [he]

private theorem pos_val {n : ℕ} (x : Fin n) : 0 < positive x := by unfold positive; omega

private theorem abs_positive {n : ℕ} (x : Fin n) : (positive x).natAbs = x.val + 1 := by
  unfold positive
  omega

private theorem abs_le_positive {n : ℕ} (f : labels n) (x : Fin n) :
    (f.val x).natAbs ≤ (positive x).natAbs := by rw [abs_positive]; exact f.property.1 x

private def eval {n : ℕ} (f : labels n) (z : ℤ) : ℤ :=
  if h : 0 < z.natAbs ∧ z.natAbs ≤ n then
    let x : Fin n := ⟨z.natAbs - 1, by omega⟩
    if 0 < z then f.val x else -f.val x
  else 0

private theorem eval_pos {n : ℕ} (f : labels n) (x : Fin n) :
    eval f (positive x) = f.val x := by
  have h : 0 < (positive x).natAbs ∧ (positive x).natAbs ≤ n := by
    rw [abs_positive]
    omega
  rw [eval, dite_eq_left h, ite_eq_left (pos_val x)]
  congr 1

private theorem eval_zero {n : ℕ} (f : labels n) : eval f 0 = 0 := by simp [eval]

private theorem eval_neg {n : ℕ} (f : labels n) (z : ℤ) : eval f (-z) = -eval f z := by
  by_cases h : 0 < z.natAbs ∧ z.natAbs ≤ n
  · have hn : 0 < (-z).natAbs ∧ (-z).natAbs ≤ n := by simpa using h
    rw [eval, dite_eq_left hn, eval, dite_eq_left h]
    have he : (⟨(-z).natAbs - 1, by omega⟩ : Fin n) = ⟨z.natAbs - 1, by omega⟩ := by
      apply Fin.ext
      simp
    dsimp only
    rw [he]
    split <;> split <;> simp_all <;> omega
  · have hn : ¬ (0 < (-z).natAbs ∧ (-z).natAbs ≤ n) := by simpa using h
    rw [eval, dite_eq_right hn, eval, dite_eq_right h, neg_zero]

private theorem signed_cases {n : ℕ} {z : ℤ} (hz : z ∈ interval n) :
    z = 0 ∨ ∃ x : Fin n, z = positive x ∨ z = -positive x := by
  by_cases h : z = 0
  · exact Or.inl h
  have ha := mem_interval_iff.mp hz
  refine Or.inr ⟨⟨z.natAbs - 1, by omega⟩, ?_⟩
  unfold positive
  dsimp only
  omega

private theorem eval_abs_le {n : ℕ} (f : labels n) {z : ℤ} (hz : z ∈ interval n) :
    (eval f z).natAbs ≤ z.natAbs := by
  rcases signed_cases hz with h | ⟨x, h | h⟩
  · simp [h, eval_zero]
  · rw [h, eval_pos]; exact abs_le_positive f x
  · rw [h, eval_neg, eval_pos, Int.natAbs_neg, Int.natAbs_neg]; exact abs_le_positive f x

private theorem eval_fixed {n : ℕ} (f : labels n) {z : ℤ} (hz : z ∈ interval n) :
    eval f (eval f z) = eval f z := by
  have he := eval_abs_le f hz
  have ha := mem_interval_iff.mp hz
  rcases signed_cases (mem_interval_iff.mpr (he.trans ha)) with h | ⟨x, h | h⟩
  · rw [h, eval_zero]
  · have hr : f.val x = positive x := by
      rcases signed_cases hz with e | ⟨y, e | e⟩
      · rw [e, eval_zero] at h
        have := pos_val x
        omega
      · rw [e, eval_pos] at h
        exact f.property.2 y x (by rw [h, abs_positive])
      · rw [e, eval_neg, eval_pos] at h
        apply f.property.2 y x
        have habs := congrArg Int.natAbs h
        simpa [abs_positive] using habs
    rw [h, eval_pos, hr]
  · have hr : f.val x = positive x := by
      rcases signed_cases hz with e | ⟨y, e | e⟩
      · rw [e, eval_zero] at h
        have := pos_val x
        omega
      · rw [e, eval_pos] at h
        apply f.property.2 y x
        have habs := congrArg Int.natAbs h
        simpa [abs_positive] using habs
      · rw [e, eval_neg, eval_pos, neg_inj] at h
        exact f.property.2 y x (by rw [h, abs_positive])
    rw [h, eval_neg, eval_pos, hr]

private def evalSetoid {n : ℕ} (f : labels n) : Setoid ℤ where
  r a b := eval f a = eval f b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private def decodePart {n : ℕ} (f : labels n) : Finpartition (interval n) :=
  @Finpartition.ofSetSetoid ℤ _ (evalSetoid f) (interval n) (fun a b =>
    inferInstanceAs (Decidable (eval f a = eval f b)))

private theorem mem_decode_part {n : ℕ} (f : labels n) {x y : ℤ} :
    y ∈ (decodePart f).part x ↔ x ∈ interval n ∧ y ∈ interval n ∧ eval f x = eval f y :=
  @Finpartition.mem_part_ofSetSetoid_iff_rel ℤ _ x (evalSetoid f) (interval n)
    (fun a b => inferInstanceAs (Decidable (eval f a = eval f b))) y

private theorem decode_part_neg {n : ℕ} (f : labels n) {x : ℤ} (hx : x ∈ interval n) :
    (decodePart f).part (-x) = ((decodePart f).part x).image (fun z => -z) := by
  ext y
  rw [mem_neg_image, mem_decode_part, mem_decode_part, eval_neg f x, eval_neg f y,
    neg_mem_interval, neg_mem_interval]
  constructor <;> rintro ⟨_, hy, h⟩ <;> exact ⟨hx, hy, by omega⟩

private def decode {n : ℕ} (f : labels n) : signedPartitions n := by
  refine ⟨decodePart f, isTypeBSetPartition_iff_neg_closed_and_zero_mem.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨x, hx, hxb⟩ := (decodePart f).part_surjOn hb
    rw [← hxb, ← decode_part_neg f hx]
    exact (decodePart f).part_mem.mpr (neg_mem_interval.mpr hx)
  · intro b hb he
    obtain ⟨x, hx, hxb⟩ := (decodePart f).part_surjOn hb
    have hm : -x ∈ b := by
      rw [← he, mem_neg_image, neg_neg, ← hxb]
      exact (decodePart f).mem_part hx
    rw [← hxb, mem_decode_part, neg_mem_interval, eval_neg] at hm
    rw [← hxb, mem_decode_part, eval_zero]
    exact ⟨hx, by simp [interval], by omega⟩

private theorem anchor_eq_iff {n : ℕ} (P : signedPartitions n) {a b : ℤ}
    (ha : a ∈ interval n) (hb : b ∈ interval n) :
    anchor P a = anchor P b ↔ b ∈ P.1.part a := by
  obtain ⟨ha', hma⟩ := anchor_spec P ha
  obtain ⟨hb', hmb⟩ := anchor_spec P hb
  have hpa := P.1.part_eq_of_mem (P.1.part_mem.mpr ha'.mem_interval) hma
  constructor
  · intro h
    rwa [hpa, h]
  · intro h
    exact (anchor_eq P hb ha' (hpa ▸ h)).symm

private theorem eval_encode {n : ℕ} (P : signedPartitions n) {x : ℤ} (hx : x ∈ interval n) :
    eval (encode P) x = anchor P x := by
  rcases signed_cases hx with h | ⟨y, h | h⟩
  · rw [h, eval_zero, anchor_zero]
  · rw [h, eval_pos]; rfl
  · rw [h, eval_neg, eval_pos, anchor_neg P (positive_mem y)]; rfl

private theorem decode_encode_part {n : ℕ} (P : signedPartitions n) {x : ℤ}
    (hx : x ∈ interval n) : (decodePart (encode P)).part x = P.1.part x := by
  ext y
  rw [mem_decode_part]
  by_cases hy : y ∈ interval n
  · rw [eval_encode P hx, eval_encode P hy, anchor_eq_iff P hx hy]
    simp only [hx, hy, true_and]
  · exact iff_of_false (fun h => hy h.2.1) (fun h => hy (P.1.part_subset x h))

private theorem decode_encode {n : ℕ} (P : signedPartitions n) : decode (encode P) = P := by
  apply Subtype.ext
  apply Finpartition.ext
  ext b
  constructor <;> intro hb
  · obtain ⟨x, hx, rfl⟩ := (decodePart (encode P)).part_surjOn hb
    rw [decode_encode_part P hx]
    exact P.1.part_mem.mpr hx
  · obtain ⟨x, hx, rfl⟩ := P.1.part_surjOn hb
    rw [← decode_encode_part P hx]
    exact (decodePart (encode P)).part_mem.mpr hx

private theorem eval_isAnchor {n : ℕ} (f : labels n) {x : ℤ} (hx : x ∈ interval n) :
    IsAnchor (decode f) (eval f x) := by
  by_cases h : eval f x = 0
  · exact Or.inl h
  right
  let p : ℤ := (eval f x).natAbs
  have hxp : (eval f x).natAbs ≤ n := (eval_abs_le f hx).trans (mem_interval_iff.mp hx)
  have hpI : p ∈ interval n := mem_interval_iff.mpr (by dsimp [p]; omega)
  have hp : 0 < p := by dsimp [p]; omega
  have hfix : eval f p = p := by
    have hf := eval_fixed f hx
    have hh : p = eval f x ∨ p = -eval f x := by dsimp [p]; omega
    rcases hh with hh | hh
    · rw [hh, hf]
    · rw [hh, eval_neg, hf]
  change p ∈ adlerBlockLabels (decodePart f)
  apply mem_adlerBlockLabels.mpr
  refine ⟨mem_Icc.mpr ⟨by omega, (mem_Icc.mp hpI).2⟩, fun q hq => ⟨?_, ?_⟩⟩
  · intro hpos
    obtain ⟨_, hqI, he⟩ := (mem_decode_part f).mp hq
    have ha := eval_abs_le f hqI
    rw [← he, hfix] at ha
    omega
  · intro hneg
    obtain ⟨_, hqI, he⟩ := (mem_decode_part f).mp hq
    have ha := eval_abs_le f hqI
    rw [← he, hfix] at ha
    by_contra hle
    have hqp : q = -p := by omega
    rw [hqp, eval_neg, hfix] at he
    omega

private theorem encode_decode {n : ℕ} (f : labels n) : encode (decode f) = f := by
  apply Subtype.ext
  funext x
  change anchor (decode f) (positive x) = f.val x
  rw [← eval_pos f x]
  have h := positive_mem x
  apply anchor_eq (decode f) h (eval_isAnchor f h)
  apply (mem_decode_part f).mpr
  exact ⟨mem_interval_iff.mpr ((eval_abs_le f h).trans (mem_interval_iff.mp h)), h, eval_fixed f h⟩

private noncomputable def signedEquiv (n : ℕ) : signedPartitions n ≃ labels n :=
  ⟨encode, decode, decode_encode, encode_decode⟩

private def roots {n : ℕ} (p : labels n) : Finset (Fin n) :=
  univ.filter (fun x => p.val x = positive x)

private theorem mem_roots {n : ℕ} (p : labels n) (x : Fin n) :
    x ∈ roots p ↔ p.val x = positive x := by simp [roots]

private abbrev Grade (n k : ℕ) := {p : labels n // (roots p).card = k}

private def restrict {n : ℕ} (q : labels (n + 1)) : labels n :=
  ⟨fun x => q.val x.castSucc, fun x => q.property.1 x.castSucc,
    fun x y h => q.property.2 x.castSucc y.castSucc h⟩

private def smallTail {n : ℕ} (p : labels n) (z : ℤ) : Prop :=
  z.natAbs ≤ n ∧ ∀ y : Fin n, z.natAbs = y.val + 1 → p.val y = positive y

private abbrev Tail {n : ℕ} (p : labels n) :=
  {z : ℤ // z = positive (Fin.last n) ∨ smallTail p z}

private def getTail {n : ℕ} (q : labels (n + 1)) : Tail (restrict q) :=
  ⟨q.val (Fin.last n), by
    have hb : (q.val (Fin.last n)).natAbs ≤ n + 1 := q.property.1 (Fin.last n)
    by_cases h : (q.val (Fin.last n)).natAbs = n + 1
    · exact Or.inl (q.property.2 (Fin.last n) (Fin.last n) h)
    · exact Or.inr ⟨by omega, fun y hy => q.property.2 (Fin.last n) y.castSucc hy⟩⟩

private def extend {n : ℕ} (p : labels n) (t : Tail p) : labels (n + 1) := by
  let f : Fin (n + 1) → ℤ := Fin.lastCases t.val p.val
  have old (x : Fin n) : f x.castSucc = p.val x := by simp [f]
  have top : f (Fin.last n) = t.val := by simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro x
    refine Fin.lastCases ?_ (fun a => ?_) x
    · rw [top]
      change t.val.natAbs ≤ n + 1
      rcases t.property with h | ⟨h, _⟩
      · rw [h, abs_positive]; rfl
      · omega
    · rw [old]
      exact p.property.1 a
  · intro x y
    refine Fin.lastCases ?_ (fun a => ?_) x
    · refine Fin.lastCases ?_ (fun b => ?_) y
      · rw [top]
        change t.val.natAbs = n + 1 → t.val = positive (Fin.last n)
        rcases t.property with h | ⟨h, _⟩
        · exact fun _ => h
        · omega
      · rw [top, old]
        change t.val.natAbs = b.val + 1 → p.val b = positive b
        rcases t.property with h | ⟨_, h⟩
        · rw [h, abs_positive]
          have hb := b.isLt
          change n + 1 = b.val + 1 → p.val b = positive b
          omega
        · exact h b
    · refine Fin.lastCases ?_ (fun b => ?_) y
      · rw [old]
        change (p.val a).natAbs = n + 1 → f (Fin.last n) = positive (Fin.last n)
        have ha := a.isLt
        have hp := p.property.1 a
        omega
      · rw [old, old]
        exact p.property.2 a b

private theorem extend_last {n : ℕ} (p : labels n) (t : Tail p) :
    (extend p t).val (Fin.last n) = t.val := by simp [extend]

private theorem extend_old {n : ℕ} (p : labels n) (t : Tail p) (x : Fin n) :
    (extend p t).val x.castSucc = p.val x := by simp [extend]

private theorem restrict_extend {n : ℕ} (p : labels n) (t : Tail p) :
    restrict (extend p t) = p := by
  apply Subtype.ext
  funext x
  exact extend_old p t x

private def snocEquiv (n : ℕ) : (Σ p : labels n, Tail p) ≃ labels (n + 1) where
  toFun s := extend s.1 s.2
  invFun q := ⟨restrict q, getTail q⟩
  left_inv := by
    rintro ⟨p, t⟩
    refine Sigma.ext (restrict_extend p t) ?_
    change HEq (getTail (extend p t)) t
    apply (Subtype.heq_iff_coe_eq (fun z => by rw [restrict_extend p t])).mpr
    exact extend_last p t
  right_inv q := by
    apply Subtype.ext
    funext x
    refine Fin.lastCases ?_ (fun y => ?_) x
    · exact extend_last (restrict q) (getTail q)
    · exact extend_old (restrict q) (getTail q) y

private abbrev Pick {n : ℕ} (p : labels n) := Option (Bool × ↥(roots p))

private def signedRoot {n : ℕ} (b : Bool) (x : Fin n) : ℤ :=
  if b then Int.negSucc x.val else Int.ofNat (x.val + 1)

private theorem signedRoot_abs {n : ℕ} (b : Bool) (x : Fin n) :
    (signedRoot b x).natAbs = x.val + 1 := by cases b <;> rfl

private def encodeSmall {n : ℕ} (p : labels n) (t : {z : ℤ // smallTail p z}) : Pick p := by
  obtain ⟨z, hb, hr⟩ := t
  cases z with
  | ofNat m =>
    cases m with
    | zero => exact none
    | succ m =>
      have hm : m + 1 ≤ n := hb
      let y : Fin n := ⟨m, by omega⟩
      exact some (false, ⟨y, (mem_roots p y).mpr (hr y rfl)⟩)
  | negSucc m =>
    have hm : m + 1 ≤ n := hb
    let y : Fin n := ⟨m, by omega⟩
    exact some (true, ⟨y, (mem_roots p y).mpr (hr y rfl)⟩)

private def decodeSmall {n : ℕ} (p : labels n) : Pick p → {z : ℤ // smallTail p z}
  | none => ⟨0, Nat.zero_le _, by
      intro y h
      change 0 = y.val + 1 at h
      omega⟩
  | some (b, y) => ⟨signedRoot b y.val,
      by rw [signedRoot_abs]; exact y.val.isLt,
      by
        intro j h
        rw [signedRoot_abs] at h
        have hj : y.val = j := Fin.ext (by omega)
        subst j
        exact (mem_roots p y.val).mp y.property⟩

private def smallEquiv {n : ℕ} (p : labels n) : {z : ℤ // smallTail p z} ≃ Pick p where
  toFun := encodeSmall p
  invFun := decodeSmall p
  left_inv := by
    rintro ⟨z, hb, hr⟩
    apply Subtype.ext
    cases z with
    | ofNat m => cases m <;> rfl
    | negSucc m => rfl
  right_inv := by
    rintro (_ | ⟨b, ⟨⟨m, hm⟩, hr⟩⟩)
    · rfl
    · cases b <;> rfl

private theorem low_not_new {n : ℕ} {p : labels n} {z : ℤ} (h : smallTail p z) :
    z ≠ positive (Fin.last n) := by
  intro he
  have hb := h.1
  rw [he, abs_positive] at hb
  change n + 1 ≤ n at hb
  omega

private def extendChoice {n : ℕ} (p : labels n) : Option (Pick p) → Tail p
  | none => ⟨positive (Fin.last n), Or.inl rfl⟩
  | some t => ⟨((smallEquiv p).symm t).val, Or.inr ((smallEquiv p).symm t).property⟩

private def choiceEquiv {n : ℕ} (p : labels n) : Option (Pick p) ≃ Tail p where
  toFun := extendChoice p
  invFun t := if h : t.val = positive (Fin.last n) then none
    else some (smallEquiv p ⟨t.val, t.property.resolve_left h⟩)
  left_inv := by
    rintro (_ | t)
    · simp [extendChoice]
    · have h := low_not_new ((smallEquiv p).symm t).property
      simp [extendChoice, h]
  right_inv t := by
    by_cases h : t.val = positive (Fin.last n)
    · apply Subtype.ext
      simp [extendChoice, h]
    · apply Subtype.ext
      simp [dite_eq_right h, extendChoice]

private def insertEquiv (n : ℕ) : (Σ p : labels n, Option (Pick p)) ≃ labels (n + 1) :=
  (Equiv.sigmaCongrRight choiceEquiv).trans (snocEquiv n)

private theorem roots_extend {n : ℕ} (p : labels n) (t : Tail p) :
    roots (extend p t) =
      if t.val = positive (Fin.last n) then insert (Fin.last n) ((roots p).map Fin.castSuccEmb)
      else (roots p).map Fin.castSuccEmb := by
  have hlast : Fin.last n ∉ (roots p).map Fin.castSuccEmb := by simp
  ext x
  refine Fin.lastCases ?_ (fun y => ?_) x
  · rw [mem_roots, extend_last]
    split <;> simp [*]
  · rw [mem_roots, extend_old]
    split <;> simp [*, mem_roots, positive]

private theorem roots_insert_card {n : ℕ} (s : Σ p : labels n, Option (Pick p)) :
    (roots (insertEquiv n s)).card =
      match s.2 with
      | none => (roots s.1).card + 1
      | some _ => (roots s.1).card := by
  obtain ⟨p, _ | t⟩ := s
  · change (roots (extend p (extendChoice p none))).card = _
    rw [roots_extend]
    simp [extendChoice]
  · change (roots (extend p (extendChoice p (some t)))).card = _
    rw [roots_extend]
    have h := low_not_new ((smallEquiv p).symm t).property
    simp [extendChoice, h]

private def splitGrade {α : Type} (g : α → ℕ) (X : α → Type) (k : ℕ) :
    {s : (Σ a, Option (X a)) //
      (match s.2 with | none => g s.1 + 1 | some _ => g s.1) = k} ≃
      ({a : α // g a + 1 = k} ⊕ (Σ a : {a : α // g a = k}, X a.val)) where
  toFun
    | ⟨⟨a, none⟩, h⟩ => .inl ⟨a, h⟩
    | ⟨⟨a, some t⟩, h⟩ => .inr ⟨⟨a, h⟩, t⟩
  invFun
    | .inl ⟨a, h⟩ => ⟨⟨a, none⟩, h⟩
    | .inr ⟨⟨a, h⟩, t⟩ => ⟨⟨a, some t⟩, h⟩
  left_inv := by rintro ⟨⟨a, _ | t⟩, h⟩ <;> rfl
  right_inv := by rintro (⟨a, h⟩ | ⟨⟨a, h⟩, t⟩) <;> rfl

private def gradeEquiv (n k : ℕ) : Grade (n + 1) k ≃
    ({p : labels n // (roots p).card + 1 = k} ⊕ (Σ p : Grade n k, Pick p.val)) :=
  ((insertEquiv n).subtypeEquiv (fun s => by
    rw [roots_insert_card]
    obtain ⟨p, _ | t⟩ := s <;> rfl)).symm.trans
    (splitGrade (fun p => (roots p).card) Pick k)

private def zeroLabels : labels 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun x => x.elim0, fun x => x.elim0⟩
  left_inv p := by apply Subtype.ext; funext x; exact x.elim0
  right_inv u := by cases u; rfl

@[instance_reducible] private def labelsFintype : (n : ℕ) → Fintype (labels n)
  | 0 => Fintype.ofEquiv Unit zeroLabels.symm
  | n + 1 =>
    letI := labelsFintype n
    Fintype.ofEquiv _ (insertEquiv n)

private noncomputable def gradedCount (n k : ℕ) : ℕ := Nat.card (Grade n k)

private theorem gradedCount_step (n k : ℕ) :
    gradedCount (n + 1) k = Nat.card {p : labels n // (roots p).card + 1 = k} +
      (2 * k + 1) * gradedCount n k := by
  classical
  let := labelsFintype n
  let := labelsFintype (n + 1)
  have hp (p : Grade n k) : Fintype.card (Pick p.val) = 2 * k + 1 := by
    simp [p.property]
  have hs : Fintype.card (Σ p : Grade n k, Pick p.val) =
      (2 * k + 1) * Fintype.card (Grade n k) := by
    rw [Fintype.card_sigma]
    simp [hp, mul_comm]
  simpa only [gradedCount, Nat.card_eq_fintype_card, Fintype.card_sum, hs] using
    Fintype.card_congr (gradeEquiv n k)

private theorem gradedCount_succ (n k : ℕ) :
    gradedCount (n + 1) (k + 1) = (2 * k + 3) * gradedCount n (k + 1) + gradedCount n k := by
  rw [gradedCount_step]
  have e : {p : labels n // (roots p).card + 1 = k + 1} ≃ Grade n k :=
    Equiv.subtypeEquivRight (fun _ => Nat.add_right_cancel_iff)
  rw [Nat.card_congr e]
  unfold gradedCount
  ring

private theorem roots_zero (p : labels 0) : (roots p).card = 0 := by
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x => x.elim0)

private theorem gradedCount_zero_succ (k : ℕ) : gradedCount 0 (k + 1) = 0 := by
  have : IsEmpty (Grade 0 (k + 1)) := ⟨fun p => by
    have hp := p.property
    rw [roots_zero] at hp
    omega⟩
  exact Nat.card_of_isEmpty

private theorem gradedCount_zero_right (n : ℕ) : gradedCount n 0 = 1 := by
  induction n with
  | zero =>
    exact (Nat.card_congr ((Equiv.subtypeUnivEquiv fun (p : labels 0) => roots_zero p).trans
      zeroLabels)).trans (by simp)
  | succ n ih =>
    have : IsEmpty {p : labels n // (roots p).card + 1 = 0} := ⟨fun p => by
      have := p.property
      omega⟩
    rw [gradedCount_step, Nat.card_of_isEmpty, ih]

private theorem card_labels (n : ℕ) :
    Nat.card (labels n) = ∑ k ∈ range (n + 1), gradedCount n k := by
  classical
  let := labelsFintype n
  let e : labels n ≃ Σ k : Fin (n + 1), Grade n k.val :=
    { toFun := fun p =>
        ⟨⟨(roots p).card, Nat.lt_succ_of_le (by simpa using card_le_univ (roots p))⟩, p, rfl⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨k, hk⟩, p, hp⟩
        change (roots p).card = k at hp
        subst k
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  simp only [gradedCount, Nat.card_eq_fintype_card]

private def weightedStirling (m k : ℕ) : ℕ :=
  2 ^ (m - k) * Nat.stirlingSecond m k

private def chooseTransform (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ m ∈ range (n + 1), n.choose m * f m

private def typeBCoeff (n k : ℕ) : ℕ :=
  chooseTransform (fun m => weightedStirling m k) n

private theorem weightedStirling_above {m k : ℕ} (h : m < k) :
    weightedStirling m k = 0 := by
  simp [weightedStirling, Nat.stirlingSecond_eq_zero_of_lt h]

private theorem weightedStirling_succ_zero (m : ℕ) : weightedStirling (m + 1) 0 = 0 := by
  simp [weightedStirling]

private theorem weightedStirling_succ (m k : ℕ) :
    weightedStirling (m + 1) (k + 1) =
      (2 * (k + 1)) * weightedStirling m (k + 1) + weightedStirling m k := by
  have he : m + 1 - (k + 1) = m - k := by omega
  have hx :
      2 ^ (m - k) * Nat.stirlingSecond m (k + 1) =
        2 * (2 ^ (m - (k + 1)) * Nat.stirlingSecond m (k + 1)) := by
    by_cases h : k + 1 ≤ m
    · have hp : m - k = (m - (k + 1)) + 1 := by omega
      rw [hp, pow_succ]
      ac_rfl
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : m < k + 1)]
      simp
  unfold weightedStirling
  rw [he, Nat.stirlingSecond_succ_succ, mul_add, mul_left_comm (2 ^ (m - k)) (k + 1),
    ← mul_assoc (k + 1), mul_assoc (k + 1), hx]
  ring

private theorem chooseTransform_succ (f : ℕ → ℕ) (n : ℕ) :
    chooseTransform f (n + 1) = chooseTransform f n + chooseTransform (fun m => f (m + 1)) n := by
  have hlast :
      (∑ m ∈ range (n + 2), n.choose m * f m) = chooseTransform f n := by
    rw [sum_range_succ]
    simp [chooseTransform]
  have hsplit : chooseTransform f n =
      (∑ m ∈ range (n + 1), n.choose (m + 1) * f (m + 1)) + f 0 := by
    rw [← hlast, sum_range_succ']
    simp [add_comm]
  rw [chooseTransform, sum_range_succ', hsplit]
  simp only [chooseTransform, Nat.choose_succ_succ, add_mul, sum_add_distrib,
    Nat.choose_zero_right, one_mul]
  ac_rfl

private theorem typeBCoeff_zero_right (n : ℕ) : typeBCoeff n 0 = 1 := by
  unfold typeBCoeff
  induction n with
  | zero => simp [chooseTransform, weightedStirling]
  | succ n ih =>
      rw [chooseTransform_succ, ih]
      simp [chooseTransform, weightedStirling_succ_zero]

private theorem typeBCoeff_zero_succ (k : ℕ) : typeBCoeff 0 (k + 1) = 0 := by
  simp [typeBCoeff, chooseTransform, weightedStirling]

private theorem typeBCoeff_succ (n k : ℕ) :
    typeBCoeff (n + 1) (k + 1) =
      (2 * k + 3) * typeBCoeff n (k + 1) + typeBCoeff n k := by
  have hinner : chooseTransform (fun m => weightedStirling (m + 1) (k + 1)) n =
      (2 * (k + 1)) * typeBCoeff n (k + 1) + typeBCoeff n k := by
    unfold typeBCoeff chooseTransform
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    dsimp only
    rw [weightedStirling_succ]
    ring
  calc
    _ = typeBCoeff n (k + 1) + chooseTransform (fun m => weightedStirling (m + 1) (k + 1)) n :=
      chooseTransform_succ _ _
    _ = _ := by rw [hinner]; ring

private theorem eq_typeBCoeff_of_recurrence (c : ℕ → ℕ → ℕ)
    (hzero : ∀ n, c n 0 = 1) (hinit : ∀ k, c 0 (k + 1) = 0)
    (hstep : ∀ n k, c (n + 1) (k + 1) = (2 * k + 3) * c n (k + 1) + c n k) :
    ∀ n k, c n k = typeBCoeff n k := by
  intro n
  induction n with
  | zero =>
      intro k
      cases k with
      | zero => rw [hzero, typeBCoeff_zero_right]
      | succ k => rw [hinit, typeBCoeff_zero_succ]
  | succ n ih =>
      intro k
      cases k with
      | zero => rw [hzero, typeBCoeff_zero_right]
      | succ k => rw [hstep, typeBCoeff_succ, ih (k + 1), ih k]

private theorem rangeReflect (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (n + 1), f (n - i)) = ∑ i ∈ range (n + 1), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs (i : ℕ) : n.succ - (i + 1) = n - i := by omega
      rw [sum_range_succ', sum_range_succ f (n + 1)]
      simp only [hs, Nat.sub_zero, ih, add_comm]

private theorem typeBCoeff_sum (n : ℕ) :
    (∑ k ∈ range (n + 1), typeBCoeff n k) =
      ∑ i ∈ range (n + 1), n.choose i *
        (∑ k ∈ range (n - i + 1), 2 ^ (n - i - k) * Nat.stirlingSecond (n - i) k) := by
  change (∑ k ∈ range (n + 1), typeBCoeff n k) =
    ∑ i ∈ range (n + 1), n.choose i * (∑ k ∈ range (n - i + 1), weightedStirling (n - i) k)
  unfold typeBCoeff chooseTransform
  rw [sum_comm]
  calc
    _ = ∑ m ∈ range (n + 1), n.choose m * (∑ k ∈ range (m + 1), weightedStirling m k) := by
      apply sum_congr rfl
      intro m hm
      have hshort : (∑ k ∈ range (m + 1), weightedStirling m k) =
          ∑ k ∈ range (n + 1), weightedStirling m k := by
        apply sum_subset
        · exact range_mono (by have := mem_range.mp hm; omega)
        · intro k _ hk
          exact weightedStirling_above (by simp only [mem_range, not_lt] at hk; omega)
      rw [hshort, mul_sum]
    _ = _ := by
      rw [← rangeReflect (fun m => n.choose m * (∑ k ∈ range (m + 1), weightedStirling m k)) n]
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ n := by have := mem_range.mp hi; omega
      rw [Nat.choose_symm hi']

/-- **A binomial–Stirling formula for flattened Stirling permutations.** For every natural number
$n$, the number of flattened Stirling permutations of order $n + 1$ is
$$
|\mathrm{flat}(Q_{n+1})| = \sum_{i=0}^{n} \binom{n}{i} \sum_{k=0}^{n-i} 2^{n-i-k} S(n-i, k),
$$
where $S(a, k)$ are the Stirling numbers of the second kind, with $S(0, 0) = 1$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Theorem 4. -/
public theorem flattenedStirlingCount_succ_eq_sum (n : ℕ) :
    flattenedStirlingCount (n + 1) =
      ∑ i ∈ Finset.range (n + 1), n.choose i *
        ∑ k ∈ Finset.range (n - i + 1), 2 ^ (n - i - k) * Nat.stirlingSecond (n - i) k := by
  unfold flattenedStirlingCount
  rw [← (bijOn_typeBFlattenedWord n).ncard_eq]
  change Nat.card (signedPartitions n) = _
  rw [Nat.card_congr (signedEquiv n), card_labels]
  simp only [eq_typeBCoeff_of_recurrence gradedCount gradedCount_zero_right
    gradedCount_zero_succ gradedCount_succ]
  exact typeBCoeff_sum n

end MetaMathlibExt

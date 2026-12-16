/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A planar graph with choice number five

A double fan with twenty-four octahedral patches gives a graph on ninety-nine vertices.
An ordering with at most four earlier neighbors proves five-list-colorability. A six-color
list assignment obstructs four-list-colorability. Integer separation certificates verify
that the given drawing is crossing-free.

Source: T. F. Bloom, Erdős Problems, Problem #631, https://www.erdosproblems.com/631, which the
erdosproblems database lists as proved (`data/problems.yaml` at commit
02368ba0fa7c1e29c219556884c88188788b342f of https://github.com/teorth/erdosproblems); M. Voigt, List
colourings of planar graphs, Discrete Math. 120 (1993), 215-219.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631Wanted

/-- Erdős Problem 631, second question: the bound `5` is best possible, i.e. some finite planar
graph has list chromatic number exactly `5`. -/
def planarListChromaticFiveAttained : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsPlanar ∧ G.IsChoiceNumber 5

private theorem greedy {n : ℕ} (G : SimpleGraph (Fin n))
    (parents : Fin n → Finset (Fin n))
    (hlt : ∀ v, ∀ w ∈ parents v, w.val < v.val)
    (hcard : ∀ v, (parents v).card ≤ 4)
    (hadj : ∀ v w, G.Adj v w → w ∈ parents v ∨ v ∈ parents w) :
    G.IsListColorable 5 := by
  intro C _ lists hlists
  classical
  have pick (v : Fin n) (rec : ∀ w : Fin n, w.val < v.val → C) :
      ∃ c, c ∈ lists v ∧ ∀ w (hw : w ∈ parents v), c ≠ rec w (hlt v w hw) := by
    let used := (parents v).attach.image fun w => rec w.1 (hlt v w.1 w.2)
    have hused : used.card ≤ (parents v).card := by
      simpa only [used, Finset.card_attach] using
        (Finset.card_image_le (s := (parents v).attach)
          (f := fun w => rec w.1 (hlt v w.1 w.2)))
    obtain ⟨c, hc, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((hused.trans (hcard v)).trans_lt (hlists v))
    refine ⟨c, hc, ?_⟩
    intro w hw heq
    apply hnot
    exact Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, heq.symm⟩
  let step (v : Fin n) (rec : ∀ w : Fin n, w.val < v.val → C) : C :=
    Classical.choose (pick v rec)
  let color : Fin n → C := (measure Fin.val).wf.fix step
  have hcolor (v : Fin n) :
      color v ∈ lists v ∧ ∀ w ∈ parents v, color v ≠ color w := by
    have hfix : color v = step v (fun w _ => color w) :=
      WellFounded.fix_eq (measure Fin.val).wf step v
    rw [hfix]
    exact Classical.choose_spec (pick v (fun w _ => color w))
  refine ⟨SimpleGraph.Coloring.mk color ?_, fun v => (hcolor v).1⟩
  intro v w hw
  rcases hadj v w hw with hw | hv
  · exact (hcolor v).2 w hw
  · exact ((hcolor w).2 v hv).symm

private def parentRel (v w : Fin 99) : Prop :=
  w.val < v.val ∧
    if v.val < 27 then
      w.val = 0 ∨ w.val = 1 ∨ (2 ≤ w.val ∧ w.val + 1 = v.val)
    else
      let i := (v.val - 27) / 3
      let j := (v.val - 27) % 3
      if j = 0 then w.val = i + 2 ∨ w.val = i + 3
      else if j = 1 then w.val = 0 ∨ w.val = i + 3 ∨ w.val = 27 + 3 * i
      else w.val = 0 ∨ w.val = i + 2 ∨ w.val = 27 + 3 * i ∨ w.val = 28 + 3 * i

private instance (v w : Fin 99) : Decidable (parentRel v w) := by
  unfold parentRel
  infer_instance

private def parents (v : Fin 99) : Finset (Fin 99) :=
  Finset.univ.filter (parentRel v)

private def witnessGraph : SimpleGraph (Fin 99) where
  Adj v w := w ∈ parents v ∨ v ∈ parents w
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro v; simp [parents, parentRel]⟩

private theorem parents_card : ∀ v, (parents v).card ≤ 4 := by
  decide +kernel

private theorem witnessGraph_five : witnessGraph.IsListColorable 5 := by
  apply greedy witnessGraph parents ?_ parents_card (fun _ _ h => h)
  intro v w hw
  exact (Finset.mem_filter.mp hw).2.1

private def triple (i : Fin 24) : Fin 6 × Fin 6 × Fin 6 :=
  match i.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 1, 3)
  | 2 => (0, 2, 1)
  | 3 => (0, 2, 3)
  | 4 => (0, 3, 1)
  | 5 => (0, 3, 2)
  | 6 => (1, 0, 2)
  | 7 => (1, 0, 3)
  | 8 => (1, 2, 0)
  | 9 => (1, 2, 3)
  | 10 => (1, 3, 0)
  | 11 => (1, 3, 2)
  | 12 => (2, 0, 1)
  | 13 => (2, 0, 3)
  | 14 => (2, 1, 0)
  | 15 => (2, 1, 3)
  | 16 => (2, 3, 0)
  | 17 => (2, 3, 1)
  | 18 => (3, 0, 1)
  | 19 => (3, 0, 2)
  | 20 => (3, 1, 0)
  | 21 => (3, 1, 2)
  | 22 => (3, 2, 0)
  | 23 => (3, 2, 1)
  | _ => (3, 2, 1)

private def target (i : Fin 24) : Fin 6 × Fin 6 × Fin 6 :=
  let (a, b, c) := triple i
  if i.val % 2 = 0 then (a, b, c) else (a, c, b)

private def palette : Finset (Fin 6) := {0, 1, 2, 3}

private def badlists (v : Fin 99) : Finset (Fin 6) :=
  if h : v.val < 27 then palette else
    let i : Fin 24 := ⟨(v.val - 27) / 3, by omega⟩
    let (a, b, c) := target i
    let j := (v.val - 27) % 3
    if j = 0 then {b, c, 4, 5}
    else if j = 1 then {a, c, 4, 5}
    else {a, b, 4, 5}

private def spine (i : Fin 25) : Fin 99 := ⟨i.val + 2, by omega⟩

private def gadget (i : Fin 24) (j : Fin 3) : Fin 99 :=
  ⟨27 + 3 * i.val + j.val, by omega⟩

private instance (v w : Fin 99) : Decidable (witnessGraph.Adj v w) := by
  unfold witnessGraph
  infer_instance

private theorem triple_surjective : ∀ a b c : Fin 6,
    a.val < 4 → b.val < 4 → c.val < 4 → a ≠ b → a ≠ c → b ≠ c →
      ∃ i : Fin 24, triple i = (a, b, c) := by
  decide +kernel

private theorem badlists_card : ∀ v, 4 ≤ (badlists v).card := by
  decide +kernel

private theorem base_data : witnessGraph.Adj 0 1 ∧
    (∀ i : Fin 25, witnessGraph.Adj 0 (spine i) ∧
      witnessGraph.Adj 1 (spine i)) ∧
    (∀ i : Fin 24, witnessGraph.Adj (spine i.castSucc) (spine i.succ)) := by
  decide +kernel

private theorem gadget_data : ∀ i : Fin 24,
    badlists (gadget i 0) = { (target i).2.1, (target i).2.2, 4, 5 } ∧
    badlists (gadget i 1) = { (target i).1, (target i).2.2, 4, 5 } ∧
    badlists (gadget i 2) = { (target i).1, (target i).2.1, 4, 5 } ∧
    witnessGraph.Adj (gadget i 0) (spine i.castSucc) ∧
    witnessGraph.Adj (gadget i 0) (spine i.succ) ∧
    witnessGraph.Adj (gadget i 1) 0 ∧
    witnessGraph.Adj (gadget i 1) (spine i.succ) ∧
    witnessGraph.Adj (gadget i 2) 0 ∧
    witnessGraph.Adj (gadget i 2) (spine i.castSucc) ∧
    witnessGraph.Adj (gadget i 0) (gadget i 1) ∧
    witnessGraph.Adj (gadget i 0) (gadget i 2) ∧
    witnessGraph.Adj (gadget i 1) (gadget i 2) := by
  decide +kernel

private theorem forced : ∀ a b u v w : Fin 6,
    a.val < 4 → b.val < 4 → u.val < 4 → v.val < 4 → w.val < 4 →
    a ≠ b → u ≠ a → u ≠ b → v ≠ a → v ≠ b → v ≠ u →
    w ≠ a → w ≠ b → w ≠ v → w = u := by
  intro a b u v w ha hb hu hv hw hab hua hub hva hvb hvu hwa hwb hwv
  apply Fin.ext
  omega

private theorem witnessGraph_not_four : ¬ witnessGraph.IsListColorable 4 := by
  intro h
  obtain ⟨color, hmem⟩ := h (Fin 6) badlists badlists_card
  have hbase (v : Fin 99) (hv : v.val < 27) : (color v).val < 4 := by
    have hp : ∀ c ∈ palette, c.val < 4 := by decide
    exact hp _ (by simpa [badlists, hv] using hmem v)
  have hs (i : Fin 25) : (color (spine i)).val < 4 :=
    hbase _ (by dsimp [spine]; omega)
  have hperiod (k : Fin 23) :
      color (spine ⟨k.val + 2, by omega⟩) = color (spine ⟨k.val, by omega⟩) := by
    apply forced (color 0) (color 1) (color (spine ⟨k.val, by omega⟩))
      (color (spine ⟨k.val + 1, by omega⟩))
      (color (spine ⟨k.val + 2, by omega⟩))
      (hbase 0 (by decide)) (hbase 1 (by decide)) (hs _) (hs _) (hs _)
      (color.valid base_data.1)
    · exact (color.valid (base_data.2.1 _).1).symm
    · exact (color.valid (base_data.2.1 _).2).symm
    · exact (color.valid (base_data.2.1 _).1).symm
    · exact (color.valid (base_data.2.1 _).2).symm
    · exact (color.valid (base_data.2.2 ⟨k.val, by omega⟩)).symm
    · exact (color.valid (base_data.2.1 _).1).symm
    · exact (color.valid (base_data.2.1 _).2).symm
    · exact (color.valid (base_data.2.2 ⟨k.val + 1, by omega⟩)).symm
  have pattern : ∀ k (hk : k < 25),
      color (spine ⟨k, hk⟩) = if k % 2 = 0 then color (spine 0) else color (spine 1) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => intro hk; rfl
    | one => intro hk; rfl
    | more k ih _ =>
      intro hk
      rw [hperiod ⟨k, by omega⟩, ih (by omega)]
      have heq : (k + 2) % 2 = k % 2 := by omega
      rw [heq]
  obtain ⟨i, hi⟩ := triple_surjective (color 0) (color (spine 0)) (color (spine 1))
    (hbase 0 (by decide)) (hs _) (hs _)
    (color.valid (base_data.2.1 0).1) (color.valid (base_data.2.1 1).1)
    (color.valid (base_data.2.2 0))
  have ht : target i = (color 0, color (spine i.castSucc), color (spine i.succ)) := by
    unfold target
    rw [hi]
    have hleft : color (spine i.castSucc) =
        if i.val % 2 = 0 then color (spine 0) else color (spine 1) :=
      pattern i.val (by omega)
    have hright : color (spine i.succ) =
        if (i.val + 1) % 2 = 0 then color (spine 0) else color (spine 1) :=
      pattern (i.val + 1) (by omega)
    rw [hleft, hright]
    by_cases hp : i.val % 2 = 0
    · have hn : (i.val + 1) % 2 ≠ 0 := by omega
      simp only [hp, hn, ite_true, ite_false]
    · have hn : (i.val + 1) % 2 = 0 := by omega
      simp only [hp, hn, ite_true, ite_false]
  rcases gadget_data i with ⟨hl0, hl1, hl2, ha0, hb0, ha1, hb1, ha2, hb2, he01, he02, he12⟩
  rw [ht] at hl0 hl1 hl2
  have htwo (v : Fin 99) (a b : Fin 99)
      (hl : badlists v = {color a, color b, 4, 5})
      (ha : witnessGraph.Adj v a) (hb : witnessGraph.Adj v b) :
      color v = 4 ∨ color v = 5 := by
    have hm := hmem v
    rw [hl] at hm
    simpa [color.valid ha, color.valid hb] using hm
  have h0 := htwo _ _ _ hl0 ha0 hb0
  have h1 := htwo _ _ _ hl1 ha1 hb1
  have h2 := htwo _ _ _ hl2 ha2 hb2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    <;> first
      | exact color.valid he01 (h0.trans h1.symm)
      | exact color.valid he02 (h0.trans h2.symm)
      | exact color.valid he12 (h1.trans h2.symm)

private def cross (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem shared (a b c p : ℝ × ℝ) (hcross : cross a b c ≠ 0)
    (hab : p ∈ SimpleGraph.Segment a b) (hac : p ∈ SimpleGraph.Segment a c) : p = a := by
  obtain ⟨t, ht, ht1, hx, hy⟩ := hab
  obtain ⟨s, hs, hs1, hx', hy'⟩ := hac
  have heq : t * cross a b c = 0 := by
    dsimp [cross]
    linear_combination (c.1 - a.1) * (hy - hy') - (c.2 - a.2) * (hx - hx')
  have ht0 : t = 0 := (mul_eq_zero.mp heq).resolve_right hcross
  apply Prod.ext <;> simp_all

private theorem side (a b c d p : ℝ × ℝ)
    (hcross : 0 < cross a b c * cross a b d)
    (hab : p ∈ SimpleGraph.Segment a b) (hcd : p ∈ SimpleGraph.Segment c d) : False := by
  obtain ⟨t, ht, ht1, hx, hy⟩ := hab
  obtain ⟨s, hs, hs1, hx', hy'⟩ := hcd
  have hzero : cross a b p = 0 := by
    dsimp [cross]
    linear_combination (b.1 - a.1) * hy - (b.2 - a.2) * hx
  have hmix : cross a b p = (1 - s) * cross a b c + s * cross a b d := by
    dsimp [cross]
    linear_combination (b.1 - a.1) * hy' - (b.2 - a.2) * hx'
  rcases mul_pos_iff.mp hcross with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · by_cases hs0 : s = 0
    · simp only [hs0, sub_zero, one_mul, zero_mul, add_zero] at hmix
      linarith
    · have hpos : 0 < s * cross a b d := mul_pos (lt_of_le_of_ne hs (Ne.symm hs0)) hd
      have hnonneg : 0 ≤ (1 - s) * cross a b c := mul_nonneg (by linarith) hc.le
      linarith
  · by_cases hs0 : s = 0
    · simp only [hs0, sub_zero, one_mul, zero_mul, add_zero] at hmix
      linarith
    · have hneg : s * cross a b d < 0 := mul_neg_of_pos_of_neg
        (lt_of_le_of_ne hs (Ne.symm hs0)) hd
      have hnonpos : (1 - s) * cross a b c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (by linarith) hc.le
      linarith

private theorem bounds (a b p : ℝ × ℝ) (h : p ∈ SimpleGraph.Segment a b) :
    min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 := by
  obtain ⟨t, ht, ht1, hx, hy⟩ := h
  rcases le_total a.1 b.1 with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    constructor
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr hab)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hab)]
  · rw [min_eq_right hba, max_eq_left hba]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hba)]
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr hba)]

private theorem extreme (a b p : ℝ × ℝ) (h : p ∈ SimpleGraph.Segment a b)
    (hne : a.1 ≠ b.1) (hp : p.1 = a.1 ∨ p.1 = b.1) : p = a ∨ p = b := by
  obtain ⟨t, ht, ht1, hx, hy⟩ := h
  have hsub : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases hp with hp | hp
  · have heq : t * (b.1 - a.1) = 0 := by linarith
    have ht0 : t = 0 := (mul_eq_zero.mp heq).resolve_right hsub
    left
    apply Prod.ext <;> simp_all
  · have heq : (t - 1) * (b.1 - a.1) = 0 := by nlinarith
    have ht0 : t = 1 := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hsub)
    right
    apply Prod.ext <;> simp_all

private theorem box (a b c d p : ℝ × ℝ)
    (hab : p ∈ SimpleGraph.Segment a b) (hcd : p ∈ SimpleGraph.Segment c d)
    (hbox : max a.1 b.1 ≤ min c.1 d.1) (hne : a.1 ≠ b.1 ∧ c.1 ≠ d.1) :
    p ∈ ({a, b} : Set (ℝ × ℝ)) ∩ {c, d} := by
  have h1 := bounds a b p hab
  have h2 := bounds c d p hcd
  have hp1 : p.1 = max a.1 b.1 := by linarith
  have hp2 : p.1 = min c.1 d.1 := by linarith
  have he1 : p.1 = a.1 ∨ p.1 = b.1 := by
    rcases le_total a.1 b.1 with h | h
    · right; simpa only [max_eq_right h] using hp1
    · left; simpa only [max_eq_left h] using hp1
  have he2 : p.1 = c.1 ∨ p.1 = d.1 := by
    rcases le_total c.1 d.1 with h | h
    · left; simpa only [min_eq_left h] using hp2
    · right; simpa only [min_eq_right h] using hp2
  constructor
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      extreme a b p hab hne.1 he1
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      extreme c d p hcd hne.2 he2

private theorem strict_box (a b c d p : ℝ × ℝ)
    (hab : p ∈ SimpleGraph.Segment a b) (hcd : p ∈ SimpleGraph.Segment c d)
    (hbox : max a.1 b.1 < min c.1 d.1) : False := by
  have h1 := bounds a b p hab
  have h2 := bounds c d p hcd
  linarith

private theorem reverse_mem (a b p : ℝ × ℝ) (h : p ∈ SimpleGraph.Segment a b) :
    p ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, ht, ht1, hx, hy⟩ := h
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

private theorem swap_mem (a b p : ℝ × ℝ) (h : p ∈ SimpleGraph.Segment a b) :
    p.swap ∈ SimpleGraph.Segment a.swap b.swap := by
  obtain ⟨t, ht, ht1, hx, hy⟩ := h
  exact ⟨t, ht, ht1, hy, hx⟩

private def realPoint (a : ℤ × ℤ) : ℝ × ℝ := (a.1, a.2)

private def icross (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def certificate (a b c d : ℤ × ℤ) : Prop :=
  max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1 ∨
  max a.2 b.2 < min c.2 d.2 ∨ max c.2 d.2 < min a.2 b.2 ∨
  0 < icross a b c * icross a b d ∨ 0 < icross c d a * icross c d b ∨
  (max a.1 b.1 ≤ min c.1 d.1 ∧ a.1 ≠ b.1 ∧ c.1 ≠ d.1) ∨
  (max c.1 d.1 ≤ min a.1 b.1 ∧ a.1 ≠ b.1 ∧ c.1 ≠ d.1) ∨
  (max a.2 b.2 ≤ min c.2 d.2 ∧ a.2 ≠ b.2 ∧ c.2 ≠ d.2) ∨
  (max c.2 d.2 ≤ min a.2 b.2 ∧ a.2 ≠ b.2 ∧ c.2 ≠ d.2) ∨
  (a = c ∧ icross a b d ≠ 0) ∨ (a = d ∧ icross a b c ≠ 0) ∨
  (b = c ∧ icross b a d ≠ 0) ∨ (b = d ∧ icross b a c ≠ 0)

private theorem certificate_sound (a b c d : ℤ × ℤ) (h : certificate a b c d)
    (p : ℝ × ℝ) (hab : p ∈ SimpleGraph.Segment (realPoint a) (realPoint b))
    (hcd : p ∈ SimpleGraph.Segment (realPoint c) (realPoint d)) :
    p ∈ ({realPoint a, realPoint b} : Set (ℝ × ℝ)) ∩ {realPoint c, realPoint d} := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact (strict_box _ _ _ _ _ hab hcd (by dsimp [realPoint]; exact_mod_cast h)).elim
  · exact (strict_box _ _ _ _ _ hcd hab (by dsimp [realPoint]; exact_mod_cast h)).elim
  · exact (strict_box _ _ _ _ _ (swap_mem _ _ _ hab) (swap_mem _ _ _ hcd)
      (by dsimp [realPoint]; exact_mod_cast h)).elim
  · exact (strict_box _ _ _ _ _ (swap_mem _ _ _ hcd) (swap_mem _ _ _ hab)
      (by dsimp [realPoint]; exact_mod_cast h)).elim
  · exact (side _ _ _ _ _ (by dsimp [cross, realPoint]; exact_mod_cast h) hab hcd).elim
  · exact (side _ _ _ _ _ (by dsimp [cross, realPoint]; exact_mod_cast h) hcd hab).elim
  · exact box _ _ _ _ _ hab hcd (by dsimp [realPoint]; exact_mod_cast h.1)
      (by dsimp [realPoint]; exact_mod_cast h.2)
  · exact (box _ _ _ _ _ hcd hab (by dsimp [realPoint]; exact_mod_cast h.1)
      (by dsimp [realPoint]; exact_mod_cast h.2.symm)).symm
  · have hb := box _ _ _ _ _ (swap_mem _ _ _ hab) (swap_mem _ _ _ hcd)
      (by dsimp [realPoint]; exact_mod_cast h.1)
      (by dsimp [realPoint]; exact_mod_cast h.2)
    simpa only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.swap_inj] using
      hb
  · have hb := box _ _ _ _ _ (swap_mem _ _ _ hcd) (swap_mem _ _ _ hab)
      (by dsimp [realPoint]; exact_mod_cast h.1)
      (by dsimp [realPoint]; exact_mod_cast h.2.symm)
    simpa only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.swap_inj] using
      hb.symm
  · rcases h with ⟨rfl, hc⟩
    have hp := shared _ _ _ _ (by dsimp [cross, realPoint]; exact_mod_cast hc) hab hcd
    simp [hp]
  · rcases h with ⟨rfl, hc⟩
    have hp := shared _ _ _ _ (by dsimp [cross, realPoint]; exact_mod_cast hc) hab
      (reverse_mem _ _ _ hcd)
    simp [hp]
  · rcases h with ⟨rfl, hc⟩
    have hp := shared _ _ _ _ (by dsimp [cross, realPoint]; exact_mod_cast hc)
      (reverse_mem _ _ _ hab) hcd
    simp [hp]
  · rcases h with ⟨rfl, hc⟩
    have hp := shared _ _ _ _ (by dsimp [cross, realPoint]; exact_mod_cast hc)
      (reverse_mem _ _ _ hab) (reverse_mem _ _ _ hcd)
    simp [hp]

private def position (v : Fin 99) : ℤ × ℤ :=
  if v.val = 0 then (0, 0) else if v.val = 1 then (20, 0)
  else if v.val < 27 then (10, 250 - 10 * ((v.val - 2 : ℕ) : ℤ))
  else
    let i : ℤ := ((v.val - 27) / 3 : ℕ)
    let j := (v.val - 27) % 3
    if j = 0 then (8, 196 - 8 * i)
    else if j = 1 then (4, 97 - 4 * i)
    else (4, 99 - 4 * i)

private theorem position_injective : Function.Injective position := by
  decide +kernel

private def drawing (v : Fin 99) : ℝ × ℝ := realPoint (position v)

private theorem drawing_injective : Function.Injective drawing := by
  intro v w h
  apply position_injective
  apply Prod.ext
  · have heq := congrArg Prod.fst h
    dsimp [drawing, realPoint] at heq
    exact_mod_cast heq
  · have heq := congrArg Prod.snd h
    dsimp [drawing, realPoint] at heq
    exact_mod_cast heq

private def edges : List (Fin 99 × Fin 99) :=
  (List.finRange 99).flatMap fun v =>
    ((List.finRange 99).filter fun w => decide (parentRel v w)).map fun w => (w, v)

private theorem edge_mem (v w : Fin 99) (h : w ∈ parents v) : (w, v) ∈ edges := by
  apply List.mem_flatMap.mpr
  refine ⟨v, by simp, ?_⟩
  exact List.mem_map.mpr ⟨w, List.mem_filter.mpr
    ⟨by simp, by simpa using (Finset.mem_filter.mp h).2⟩, rfl⟩

private instance (a b c d : ℤ × ℤ) : Decidable (certificate a b c d) := by
  unfold certificate
  infer_instance

private theorem drawing_certificate :
    (edges.all fun e => edges.all fun f => decide (e = f ∨
      certificate (position e.1) (position e.2) (position f.1) (position f.2))) = true := by
  decide +kernel

private theorem edge_rep (v w : Fin 99) (h : witnessGraph.Adj v w) :
    ∃ e ∈ edges, ({v, w} : Set (Fin 99)) = {e.1, e.2} ∧
      ({drawing v, drawing w} : Set (ℝ × ℝ)) = {drawing e.1, drawing e.2} ∧
      SimpleGraph.Segment (drawing v) (drawing w) =
        SimpleGraph.Segment (drawing e.1) (drawing e.2) := by
  rcases h with h | h
  · refine ⟨(w, v), edge_mem v w h, Set.pair_comm _ _, Set.pair_comm _ _, ?_⟩
    exact Set.ext fun p => ⟨reverse_mem _ _ p, reverse_mem _ _ p⟩
  · exact ⟨(v, w), edge_mem w v h, rfl, rfl, rfl⟩

private theorem witnessGraph_planar : witnessGraph.IsPlanar := by
  right
  refine ⟨drawing, drawing_injective, ?_, ?_⟩
  · intro v w h
    exact drawing_injective.ne (witnessGraph.ne_of_adj h)
  · intro v w x y hvw hxy hne p hp
    obtain ⟨e, he, hes, hep, hem⟩ := edge_rep v w hvw
    obtain ⟨f, hf, hfs, hfp, hfm⟩ := edge_rep x y hxy
    rw [hes, hfs] at hne
    have hef : e ≠ f := by intro h; subst f; exact hne rfl
    have hc : e = f ∨ certificate (position e.1) (position e.2)
        (position f.1) (position f.2) := of_decide_eq_true
      ((List.all_eq_true.mp (List.all_eq_true.mp drawing_certificate e he)) f hf)
    rw [hem, hfm] at hp
    rw [hep, hfp]
    exact certificate_sound _ _ _ _ (hc.resolve_left hef) p hp.1 hp.2

/--
Some finite planar graph has choice number `5`: for some `n` there is a simple graph `G` on `Fin n`
that is straight-line planar (`SimpleGraph.IsPlanar`) and is `5`-list-colorable but not
`r`-list-colorable for any `r < 5` (`SimpleGraph.IsChoiceNumber 5`). Voigt constructed a planar
graph with list chromatic number `5`, so the bound is best possible (a simpler example is due to
Gutner); the erdosproblems database lists the problem as proved (`data/problems.yaml` at commit
02368ba0fa7c1e29c219556884c88188788b342f of https://github.com/teorth/erdosproblems). Source: T. F.
Bloom, Erdős Problems, Problem #631, https://www.erdosproblems.com/631; resolution: C. Thomassen,
Every planar graph is 5-choosable, J. Combin. Theory Ser. B (1994), 180-181; M. Voigt, List
colourings of planar graphs, Discrete Math. 120 (1993), 215-219; Thomassen proved χ_L(G) ≤ 5 for
planar G and Voigt constructed a planar graph with χ_L(G) = 5 (a simpler one by Gutner, 1996).
-/
public theorem planarListChromaticFiveAttained_holds : planarListChromaticFiveAttained := by
  refine ⟨99, witnessGraph, witnessGraph_planar, witnessGraph_five, ?_⟩
  intro r hr h
  exact witnessGraph_not_four (h.mono (Nat.le_of_lt_succ hr))

end MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631Wanted

end

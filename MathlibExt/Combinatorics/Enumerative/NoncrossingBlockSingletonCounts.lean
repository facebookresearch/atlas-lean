/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LonelyMarriageableSingles
import all MathlibExt.Combinatorics.Enumerative.EvenNoncrossingDyckDescents
import all MathlibExt.Combinatorics.Enumerative.ColoredCompositionsDyckPolygons
import MathlibExt.Combinatorics.Lists.RaneyCycleLemma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Noncrossing partitions with zero or one singleton

Read block sizes at their closing vertices, in reverse order. Each closure removes a suffix
of the open stack; the intervening gaps have already been closed. Thus the sizes determine
both the noncrossing partition and its singleton positions. A terminal zero turns these
sizes into a word to which Raney's cycle lemma applies.

Choose the positions of the entries of size at least two and of the singleton entries.
Distributing the excess over two among the large entries gives the remaining binomial factor.
-/

namespace MetaMathlibExt
namespace SingletonCounts

open Finset choose_mul_coloredDyckPathCount_eq

private def sizes : {n : ℕ} → EndMap n → List ℕ
  | 0, _ => []
  | n + 1, p => (p.fiber n).card :: sizes p.cut

private def feasible (r : ℕ) (l : List ℕ) : Prop :=
  ∀ t ≤ l.length, t ≤ r + (l.take t).sum

private theorem sizes_spec {n : ℕ} (p : EndMap n) :
    (sizes p).length = n ∧ (sizes p).sum + (p.fiber n).card = n ∧
      feasible (p.fiber n).card (sizes p) := by
  induction n with
  | zero => simp [sizes, feasible, EndMap.fiber]
  | succ n ih =>
    obtain ⟨hl, hs, hv⟩ := ih p.cut
    have hp := pending_card p
    simp only [sizes, List.length_cons, List.sum_cons, hl]
    refine ⟨trivial, by omega, ?_⟩
    rintro (_ | t) ht
    · exact Nat.zero_le _
    · have := hv t (by simpa using ht)
      simp only [List.take_succ_cons, List.sum_cons]; omega

private theorem sizes_injective (n : ℕ) : Function.Injective (@sizes n) := by
  induction n with
  | zero =>
    intro p q _
    apply EndMap.eq_of_label; funext i; rw [p.outside i (by omega), q.outside i (by omega)]
  | succ n ih =>
    intro p q he
    obtain ⟨hc, ht⟩ := List.cons.inj he
    have hecut : p.cut = q.cut := ih ht
    have hs := fiber_isStackSuffix q
    rw [← hecut] at hs
    have he' := IsStackSuffix.eq_of_card (fiber_isStackSuffix p) hs hc
    calc p = p.cut.close (p.fiber n) (fiber_isStackSuffix p) := (close_cut p).symm
         _ = q.cut.close (q.fiber n) (fiber_isStackSuffix q) := by congr 1
         _ = q := close_cut q

private theorem realize_sizes (l : List ℕ) (r : ℕ) (hs : l.sum + r = l.length)
    (hv : feasible r l) : ∃ p : EndMap l.length, sizes p = l ∧ (p.fiber l.length).card = r := by
  induction l generalizing r with
  | nil =>
    let p : EndMap 0 := ofPartition (NoncrossingPartition.discrete 0)
    exact ⟨p, rfl, by simpa [p, ofPartition_pending] using hs.symm⟩
  | cons k l ih =>
    have hk := hv 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hk
    simp only [List.sum_cons, List.length_cons] at hs
    obtain ⟨p, hl, hr⟩ := ih (r + k - 1) (by omega) (by
      intro t ht
      have := hv (t + 1) (by simpa using ht)
      simp only [List.take_succ_cons, List.sum_cons] at this
      omega)
    obtain ⟨b, hb, hcard⟩ := exists_stackSuffix p.stack k (by rw [card_stack, hr]; omega)
    refine ⟨p.close b hb, ?_, ?_⟩
    · simp only [sizes, fiber_close, cut_close, hl, hcard]
    · have := pending_card (p.close b hb)
      rw [fiber_close, cut_close, hr, hcard] at this
      exact (by change ((p.close b hb).fiber (l.length + 1)).card = r; omega)

private def word {n : ℕ} (p : _root_.NoncrossingPartition n) := sizes (ofPartition p)

private theorem word_inj (n : ℕ) : Function.Injective (@word n) :=
  (sizes_injective n).comp (ofPartition_injective n)

private theorem sizes_filter {n : ℕ} (p : EndMap n) (v : ℕ → Prop) [DecidablePred v] :
    ((sizes p).filter v).length = ((range n).filter (fun j => v (p.fiber j).card)).card := by
  induction n with
  | zero => simp [sizes]
  | succ n ih =>
    have h : ((range n).filter fun j => v (p.fiber j).card) =
        ((range n).filter fun j => v (p.cut.fiber j).card) :=
      filter_congr fun j hj => by rw [old_fiber p (mem_range.mp hj)]
    rw [sizes, Finset.range_add_one, filter_insert, h, List.filter_cons]
    split_ifs <;> simp_all

-- The nonempty fibers correspond bijectively to actual blocks by the last vertex.
private theorem block_stat {n : ℕ} (P : _root_.NoncrossingPartition n) (v : ℕ → Prop)
    [DecidablePred v] (hv : ¬v 0) :
    ((word P).filter v).length = (P.val.parts.filter fun b => v b.card).card := by
  classical
  rw [word, sizes_filter]
  let f (b : Finset (Fin n)) := b.sup Fin.val
  symm
  have hval (a : Fin n) : f (P.val.part a) = (ofPartition P).label a := by
    rw [ofPartition_apply]; change _ = ((P.val.part a).max' _).val
    apply le_antisymm (Finset.sup_le (fun x hx => (P.val.part a).le_max' x hx))
    exact le_sup (f := Fin.val) (max'_mem ..)
  refine card_nbij f ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb, h⟩ := mem_filter.mp hb
    obtain ⟨a, ha⟩ := P.val.nonempty_of_mem_parts hb
    rw [← P.val.part_eq_of_mem hb ha, hval]
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [ofPartition_apply]; exact (blockEnd P a).isLt),
      by rw [fiber_eq_map_part, card_map, P.val.part_eq_of_mem hb ha]; exact h⟩
  · intro b hb c hc he
    obtain ⟨hb, -⟩ := mem_filter.mp hb
    obtain ⟨hc, -⟩ := mem_filter.mp hc
    obtain ⟨a, ha⟩ := P.val.nonempty_of_mem_parts hb
    obtain ⟨d, hd⟩ := P.val.nonempty_of_mem_parts hc
    rw [← P.val.part_eq_of_mem hb ha, ← P.val.part_eq_of_mem hc hd, hval, hval] at he
    simpa only [P.val.part_eq_of_mem hb ha, P.val.part_eq_of_mem hc hd] using
      (label_eq_iff_part_eq P a d).mp he
  · intro j hj
    obtain ⟨_, h⟩ := mem_filter.mp hj
    have hn : ((ofPartition P).fiber j).Nonempty := by
      apply card_pos.mp; exact Nat.pos_of_ne_zero (fun e => hv (e ▸ h))
    obtain ⟨i, hi⟩ := hn
    obtain ⟨hit, he⟩ := mem_fiber.mp hi
    let a : Fin n := ⟨i, hit⟩
    rw [← he] at h ⊢
    change v ((ofPartition P).fiber ((ofPartition P).label a)).card at h
    rw [fiber_eq_map_part, card_map] at h
    exact ⟨P.val.part a, mem_filter.mpr ⟨NoncrossingPartition.part_mem_parts _ _, h⟩, hval a⟩

private theorem word_spec {n : ℕ} (P : _root_.NoncrossingPartition n) :
    (word P).length = n ∧ (word P).sum = n ∧ feasible 0 (word P) := by
  simpa [word, ofPartition_pending] using sizes_spec (ofPartition P)

private theorem word_onto {n : ℕ} (l : List ℕ) (hl : l.length = n) (hs : l.sum = n)
    (hv : feasible 0 l) : ∃ P : _root_.NoncrossingPartition n, word P = l := by
  subst n
  obtain ⟨p, he, hr⟩ := realize_sizes l 0 (by omega) hv
  exact ⟨toPartition p, by rw [word, ofPartition_toPartition p (card_eq_zero.mp hr), he]⟩

private theorem word_pos {n : ℕ} (P : _root_.NoncrossingPartition n) :
    ((word P).filter (0 < ·)).length = P.val.parts.card := by
  rw [block_stat P (0 < ·) (by decide), filter_true_of_mem]
  exact fun b hb => card_pos.mpr (P.val.nonempty_of_mem_parts hb)

private theorem word_one {n : ℕ} (P : _root_.NoncrossingPartition n) :
    (word P).count 1 = (P.val.parts.filter fun b => b.card = 1).card := by
  have he (x : ℕ) : (x == 1) = decide (x = 1) := by
    by_cases h : x = 1 <;> simp [h]
  simpa only [List.count_eq_length_filter, he] using block_stat P (· = 1) (by decide)

private def raw (n m j : ℕ) : Finset (List ℕ) :=
  (parts 0 (n + 1) n).filter fun l => (l.filter (0 < ·)).length = m ∧ l.count 1 = j

private theorem mem_raw {l : List ℕ} {n m j : ℕ} : l ∈ raw n m j ↔
    l.length = n + 1 ∧ l.sum = n ∧ (l.filter (0 < ·)).length = m ∧ l.count 1 = j := by
  simp [raw, mem_parts, and_assoc]

private def good (l : List ℕ) := ∀ t < l.length, t ≤ (l.take t).sum

private theorem cycle {l : List ℕ} (hl : l.sum + 1 = l.length) :
    ∃! r : Fin l.length, good (l.rotate r.val) := by
  let delta (k : ℕ) : ℤ := k - 1
  have hs (w : List ℕ) : (w.map delta).sum = (w.sum : ℤ) - w.length := by
    induction w with
    | nil => simp
    | cons a w ih => simp [delta, ih]; omega
  have ht (r t : ℕ) : (((l.map delta).rotate r).take t).sum =
      (((l.rotate r).take t).sum : ℤ) - ((l.rotate r).take t).length := by
    rw [← List.map_rotate, ← List.map_take, hs]
  obtain ⟨r, hr, hu⟩ := raney_cycle_lemma_sum_neg_one_general (l.map delta) (by rw [hs]; omega)
  have iff' (i : ℕ) : good (l.rotate i) ↔
      ∀ t < (l.map delta).length, 0 ≤ (((l.map delta).rotate i).take t).sum := by
    simp only [good, List.length_map, List.length_rotate, ht, List.length_take]
    constructor <;> intro h t ht' <;> have := h t ht' <;> omega
  refine ⟨⟨r.val, by simpa using r.isLt⟩, (iff' _).2 hr, ?_⟩
  intro a ha
  have e := hu ⟨a.val, by simpa only [List.length_map] using a.isLt⟩ ((iff' _).1 ha)
  exact Fin.ext (congrArg (fun i : Fin (l.map delta).length => i.val) e)

private theorem rot_mem {l : List ℕ} {n m j : ℕ} (hl : l ∈ raw n m j) (r : ℕ) :
    l.rotate r ∈ raw n m j := by
  obtain ⟨hl, hs, hm, hj⟩ := mem_raw.mp hl
  have hp := l.rotate_perm r
  exact mem_raw.mpr ⟨hp.length_eq.trans hl, hp.sum_eq.trans hs,
    (hp.filter _).length_eq.trans hm, (hp.count_eq 1).trans hj⟩

private def fam (n m j : ℕ) := univ.filter fun P : _root_.NoncrossingPartition n =>
  P.val.parts.card = m ∧ (P.val.parts.filter fun b => b.card = 1).card = j

private theorem valid_card (n m j : ℕ) :
    ((raw n m j).filter fun l => @decide (good l) (Classical.propDecidable _)).card =
      noncrossingBlockSingletonCount n m j := by
  classical
  change _ = (fam n m j).card
  symm
  refine card_nbij (fun P => word P ++ [0]) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hm, hj⟩ := (mem_filter.mp hp).2
    obtain ⟨hl, hs, hv⟩ := word_spec p
    apply mem_filter.mpr
    refine ⟨mem_raw.mpr ?_, decide_eq_true ?_⟩
    · simpa [hl, hs, word_pos, word_one] using And.intro hm hj
    · intro t ht
      have htle : t ≤ (word p).length := by simp at ht; omega
      simpa [List.take_append_of_le_length htle] using hv t htle
  · intro p _ q _ he; exact word_inj n (List.append_cancel_right he)
  · intro w hw
    obtain ⟨hr, hg⟩ := mem_filter.mp hw
    have hgood : good w := of_decide_eq_true hg
    obtain ⟨hl, hs, hm, hj⟩ := mem_raw.mp hr
    cases w using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton l a _ =>
      have hn : l.length = n := by simpa using hl
      have hbound := hgood l.length (by simp)
      simp only [List.take_left] at hbound
      simp only [List.sum_append, List.sum_singleton] at hs
      obtain rfl : a = 0 := by omega
      obtain ⟨p, hp⟩ := word_onto l hn (by omega) (by
        intro t ht
        have h := hgood t (by simp; omega)
        simpa [List.take_append_of_le_length ht] using h)
      rw [← hp] at hm hj ⊢
      refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      simpa [word_pos, word_one] using And.intro hm hj

private theorem rotation_count (n m j : ℕ) :
    (raw n m j).card = (n + 1) * noncrossingBlockSingletonCount n m j := by
  classical
  let S := raw n m j
  let F (l : List ℕ) := if good l then 1 else 0
  have hrow (l) (hl : l ∈ S) : ∑ r ∈ range (n + 1), F (l.rotate r) = 1 := by
    obtain ⟨hlen, hsum, _⟩ := mem_raw.mp hl
    obtain ⟨r, hr, hu⟩ := cycle (l := l) (by omega)
    rw [sum_eq_single_of_mem r.val (mem_range.mpr (hlen ▸ r.isLt))]
    · exact ite_eq_left hr
    · intro i hi hne; apply ite_eq_right
      exact fun h => hne (congrArg Fin.val (hu ⟨i, hlen.symm ▸ mem_range.mp hi⟩ h))
  have hcol (i : ℕ) (hi : i < n + 1) : ∑ l ∈ S, F (l.rotate i) = ∑ l ∈ S, F l := by
    refine sum_nbij' (fun l => List.rotate l i) (fun l => List.rotate l (n + 1 - i))
      (fun _ hl => rot_mem hl _) (fun _ hl => rot_mem hl _) ?_ ?_ (fun _ _ => rfl)
    · intro l hl
      rw [List.rotate_rotate, Nat.add_sub_cancel' hi.le, ← (mem_raw.mp hl).1, List.rotate_length]
    · intro l hl
      rw [List.rotate_rotate, Nat.sub_add_cancel hi.le, ← (mem_raw.mp hl).1, List.rotate_length]
  have hvalid : ∑ l ∈ S, F l = noncrossingBlockSingletonCount n m j := by
    have h := valid_card n m j
    rw [card_filter] at h
    simpa only [decide_eq_true_eq, S, F] using h
  calc
    _ = ∑ l ∈ S, ∑ i ∈ range (n + 1), F (l.rotate i) := by
      rw [sum_congr rfl hrow]; simp [S]
    _ = ∑ i ∈ range (n + 1), ∑ l ∈ S, F l := by
      rw [sum_comm]; exact sum_congr rfl fun i hi => hcol i (mem_range.mp hi)
    _ = _ := by simp [hvalid]

private theorem filter_ofFn {N : ℕ} (x : Fin N → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.ofFn x).filter p).length = (univ.filter fun i => p (x i)).card := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, card_filter, Fin.sum_univ_succ]
    specialize ih (x ∘ Fin.succ)
    rw [card_filter] at ih
    split_ifs <;> simp_all [Function.comp_def, Nat.add_comm]

private abbrev big {N : ℕ} (x : Fin N → ℕ) := univ.filter fun i => 2 ≤ x i
private abbrev single {N : ℕ} (x : Fin N → ℕ) := univ.filter fun i => x i = 1

private theorem indices {N : ℕ} (x : Fin N → ℕ) :
    ((List.ofFn x).filter (0 < ·)).length = (big x).card + (single x).card ∧
      (List.ofFn x).count 1 = (single x).card := by
  have h : (univ.filter fun i => 0 < x i) = big x ∪ single x := by
    ext i; simp only [mem_filter_univ, mem_union]; omega
  have hd : Disjoint (big x) (single x) := disjoint_left.mpr fun i hi hj => by
    have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega
  have he (i : ℕ) : (i == 1) = decide (i = 1) := by by_cases h : i = 1 <;> simp [h]
  refine ⟨?_, ?_⟩
  · rw [filter_ofFn x (0 < ·), h, card_union_of_disjoint hd]
  · simpa only [List.count_eq_length_filter, he] using filter_ofFn x (· = 1)

-- Insert one singleton at each chosen position and add two to the excess stored at each
-- large position. Conversely, deleting the units and subtracting two recovers the packing.
private abbrev Pack (N : ℕ) := Σ _ : Finset (Fin N), Finset (Fin N) × (Fin N →₀ ℕ)

private def packings (N k j u : ℕ) : Finset (Pack N) :=
  (univ.powersetCard k).sigma fun S => Sᶜ.powersetCard j ×ˢ S.finsuppAntidiag u

private def fill {N : ℕ} (d : Pack N) (i : Fin N) :=
  (if i ∈ d.1 then d.2.2 i + 2 else 0) + (if i ∈ d.2.1 then 1 else 0)

private theorem fill_stats {N k j u : ℕ} {d : Pack N} (h : d ∈ packings N k j u) :
    big (fill d) = d.1 ∧ single (fill d) = d.2.1 ∧ d.1.card = k ∧ d.2.1.card = j ∧
      ∑ i, fill d i = u + 2 * k + j := by
  obtain ⟨hs, ht, hf⟩ := (mem_sigma.mp h).imp_right mem_product.mp
  obtain ⟨_, hk⟩ := mem_powersetCard.mp hs
  obtain ⟨hts, hj⟩ := mem_powersetCard.mp ht
  have dis (i) (hi : i ∈ d.2.1) := mem_compl.mp (hts hi)
  refine ⟨?_, ?_, hk, hj, ?_⟩
  · ext i
    rw [big, Finset.mem_filter]
    simp only [mem_univ, true_and, fill]; split_ifs <;> grind
  · ext i; specialize dis i
    rw [single, Finset.mem_filter]
    simp only [mem_univ, true_and, fill]; split_ifs <;> grind
  · simp only [fill, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_add_distrib, sum_const, smul_eq_mul, mul_one, hk, hj, (mem_finsuppAntidiag.mp hf).1]
    omega

private theorem raw_count {n k j u : ℕ} (hk : 0 < k) (h : u + 2 * k + j = n) :
    (raw n (k + j) j).card = (n + 1).choose k * ((n + 1 - k).choose j *
      (k + u - 1).choose (k - 1)) := by
  classical
  have hcard : (packings (n + 1) k j u).card = (n + 1).choose k *
      ((n + 1 - k).choose j * (k + u - 1).choose (k - 1)) := by
    rw [packings, card_sigma]
    apply (sum_const_nat (m := (n + 1 - k).choose j * (k + u - 1).choose (k - 1)) ?_).trans
    · simp
    · intro S hS
      rw [card_product, card_powersetCard, card_compl, Fintype.card_fin,
        card_finsuppAntidiag_nat_eq_choose, (mem_powersetCard.mp hS).2,
        Nat.choose_symm_of_eq_add (show k + u - 1 = u + (k - 1) by omega)]
  rw [← hcard]
  symm
  refine card_nbij (fun d => List.ofFn (fill d)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hs, ht, hsk, htj, hsum⟩ := fill_stats hd
    obtain ⟨hp, ho⟩ := indices (fill d)
    exact mem_raw.mpr ⟨List.length_ofFn, (Fin.sum_ofFn _).trans (hsum.trans h),
      by rw [hp, hs, ht, hsk, htj], by rw [ho, ht, htj]⟩
  · rintro ⟨S, T, f⟩ hd ⟨S', T', g⟩ hd' he
    have he' := List.ofFn_inj.mp he
    obtain ⟨hs, ht, _⟩ := fill_stats hd
    obtain ⟨hs', ht', _⟩ := fill_stats hd'
    obtain rfl : S = S' := hs.symm.trans ((congrArg big he').trans hs')
    obtain rfl : T = T' := ht.symm.trans ((congrArg single he').trans ht')
    have hf := (mem_finsuppAntidiag.mp (mem_product.mp (mem_sigma.mp hd).2).2).2
    have hg := (mem_finsuppAntidiag.mp (mem_product.mp (mem_sigma.mp hd').2).2).2
    congr 2
    ext i
    by_cases hi : i ∈ S
    · simpa [fill, hi] using congrFun he' i
    · exact (Finsupp.notMem_support_iff.mp (mt (@hf i) hi)).trans
        (Finsupp.notMem_support_iff.mp (mt (@hg i) hi)).symm
  · intro l hl
    obtain ⟨hlen, hsum, hpos, hone⟩ := mem_raw.mp hl
    let x (i : Fin (n + 1)) := l.get (Fin.cast hlen.symm i)
    have he : List.ofFn x = l := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hlen]
      · intro i hi hi'; rw [List.getElem_ofFn]; rfl
    obtain ⟨hp, ho⟩ := indices x
    rw [he, hpos] at hp
    rw [he, hone] at ho
    have hb : (big x).card = k := by omega
    have ht : (single x).card = j := ho.symm
    let f : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => x i - 2
    let d : Pack (n + 1) := ⟨big x, single x, f⟩
    have hx : fill d = x := by
      funext i; simp only [d, fill, big, single, mem_filter_univ]
      change (if 2 ≤ x i then (x i - 2) + 2 else 0) + (if x i = 1 then 1 else 0) = x i
      split_ifs <;> omega
    have hsup : f.support ⊆ big x := by
      intro i hi; apply (mem_filter_univ _).mpr; have hh := Finsupp.mem_support_iff.mp hi
      change x i - 2 ≠ 0 at hh; omega
    have hu : ∑ i ∈ big x, f i = u := by
      have hh := (Fin.sum_ofFn x).symm.trans (by rw [he, hsum])
      rw [← hx] at hh
      simp only [fill, d, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
        sum_add_distrib, sum_const, smul_eq_mul, mul_one, hb, ht] at hh
      omega
    refine ⟨d, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hb⟩,
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, ht⟩, mem_finsuppAntidiag.mpr ⟨hu, hsup⟩⟩⟩, ?_⟩
    · intro i hi; apply mem_compl.mpr; intro h'; have := (mem_filter.mp hi).2
      have := (mem_filter.mp h').2; omega
    · exact (congrArg List.ofFn hx).trans he

private theorem no_singleton {n m : ℕ} (hm : 1 ≤ m) (hfit : 2 * m ≤ n) :
    (noncrossingBlockSingletonCount n m 0 : ℚ) =
      1 / ((n : ℚ) - m + 1) * zeroExtendedChoose n m *
        zeroExtendedChoose ((n : ℤ) - m - 1) ((m : ℤ) - 1) := by
  have h := (rotation_count n m 0).symm.trans (raw_count (k := m) (j := 0)
    (u := n - 2 * m) hm (by omega))
  simp only [Nat.choose_zero_right, one_mul, show m + (n - 2 * m) - 1 = n - m - 1 by omega] at h
  have hn : (n + 1 - m) * noncrossingBlockSingletonCount n m 0 =
      n.choose m * (n - m - 1).choose (m - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    rw [Nat.mul_left_comm, h, ← Nat.mul_assoc, Nat.mul_comm (n + 1 - m), ← Nat.choose_mul_succ_eq]
    simp only [Nat.succ_eq_add_one]; ac_rfl
  have hd : (0 : ℚ) < (n + 1 - m : ℕ) := by exact_mod_cast (show 0 < n + 1 - m by omega)
  have he : ((n + 1 - m : ℕ) : ℚ) = n - (m : ℚ) + 1 := by
    rw [Nat.cast_sub (by omega : m ≤ n + 1), Nat.cast_add_one]; ring
  rw [show (n : ℤ) - m - 1 = ↑(n - m - 1 : ℕ) by omega,
    show (m : ℤ) - 1 = ↑(m - 1 : ℕ) by omega,
    zeroExtendedChoose_natCast, zeroExtendedChoose_natCast,
    ← he, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, eq_div_iff hd.ne']
  rw [Nat.mul_comm] at hn
  exact_mod_cast hn

private theorem one_singleton {n m : ℕ} (hm : 2 ≤ m) (hfit : 2 * m ≤ n + 1) :
    noncrossingBlockSingletonCount n m 1 = zeroExtendedChoose n ((m : ℤ) - 1) *
      zeroExtendedChoose ((n : ℤ) - m - 1) ((m : ℤ) - 2) := by
  have h := raw_count (n := n) (k := m - 1) (j := 1) (u := n - 2 * (m - 1) - 1)
    (by omega) (by omega)
  rw [rotation_count, Nat.choose_one_right, ← mul_assoc, ← Nat.choose_mul_succ_eq,
    mul_comm _ (n + 1), mul_assoc, show m - 1 + (n - 2 * (m - 1) - 1) - 1 = n - m - 1 by omega,
    show m - 1 + 1 = m by omega] at h
  rw [show (n : ℤ) - m - 1 = ↑(n - m - 1 : ℕ) by omega,
    show (m : ℤ) - 1 = ↑(m - 1 : ℕ) by omega, show (m : ℤ) - 2 = ↑(m - 2 : ℕ) by omega,
    zeroExtendedChoose_natCast, zeroExtendedChoose_natCast]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h

-- A positive entry is either a singleton or costs at least two points. When all positive
-- entries are singletons, their number is the entire sum (also for the empty word).
private theorem capacity (l : List ℕ) :
    2 * (l.filter (0 < ·)).length ≤ l.sum + l.count 1 ∧
      l.count 1 ≤ (l.filter (0 < ·)).length ∧
      ((l.filter (0 < ·)).length = l.count 1 → l.sum = l.count 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with _ | (_ | a)
    all_goals simp at *; omega

private theorem count_support {n m j : ℕ} (h : noncrossingBlockSingletonCount n m j ≠ 0) :
    2 * m ≤ n + j ∧ j ≤ m ∧ (m = j → n = j) := by
  obtain ⟨P, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hm, hj⟩ := (mem_filter.mp hp).2
  simpa only [word_pos, word_one, (word_spec P).2.1, hm, hj] using capacity (word P)

private theorem zchoose_zero {a b : ℤ} (h : b < 0 ∨ a < b) : zeroExtendedChoose a b = 0 := by
  unfold zeroExtendedChoose; split_ifs with hs
  · apply Nat.choose_eq_zero_of_lt; omega
  · rfl

end SingletonCounts

open SingletonCounts in
/-- **Counting noncrossing partitions with no or one singleton block.** Write $NC_{n,m,k}$ for the
number of noncrossing partitions of $\{0, \dots, n-1\}$ with $m$ blocks of which $k$ are
singletons, and extend the binomial coefficient $\binom{a}{b}$ to all integers $a$, $b$ by setting
it to $0$ when $a < 0$ or $b < 0$. For all natural numbers $n$ and $m$: if $(n, m) \ne (0, 0)$,
then the following holds in $\mathbb{Q}$, where $1/0$ is taken to be $0$ (the denominator
vanishes only for $m = n + 1$, where $\binom{n}{m} = 0$):
$$NC_{n,m,0} = \frac{1}{n-m+1} \binom{n}{m} \binom{n-m-1}{m-1};$$
and if $(n, m) \ne (1, 1)$, then
$$NC_{n,m,1} = \binom{n}{m-1} \binom{n-m-1}{m-2}.$$

Source: Julien Rouyer and Alain Ninet, *Two New Integer Sequences Related to Crossroads and
Catalan Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.1, Proposition 24, p. 9
(`jis-2025-25.1.1-prop-24`). -/
public theorem noncrossingBlockSingletonCount_formulas (n m : ℕ) :
    ((n, m) ≠ (0, 0) →
      (noncrossingBlockSingletonCount n m 0 : ℚ) =
        1 / ((n : ℚ) - m + 1) * zeroExtendedChoose n m *
          zeroExtendedChoose ((n : ℤ) - m - 1) ((m : ℤ) - 1)) ∧
    ((n, m) ≠ (1, 1) →
      noncrossingBlockSingletonCount n m 1 =
        zeroExtendedChoose n ((m : ℤ) - 1) * zeroExtendedChoose ((n : ℤ) - m - 1) ((m : ℤ) - 2))
    := by
  constructor
  · intro hex
    by_cases hfit : 1 ≤ m ∧ 2 * m ≤ n
    · exact no_singleton hfit.1 hfit.2
    have hem : noncrossingBlockSingletonCount n m 0 = 0 := by
      by_contra h
      obtain ⟨h₁, _, h₂⟩ := count_support h
      by_cases hm : m = 0
      · exact hex (Prod.ext (h₂ hm) hm)
      · omega
    rw [hem, zchoose_zero (a := (n : ℤ) - m - 1) (b := (m : ℤ) - 1) (by omega)]
    simp
  · intro hex
    by_cases hfit : 2 ≤ m ∧ 2 * m ≤ n + 1
    · exact one_singleton hfit.1 hfit.2
    have hem : noncrossingBlockSingletonCount n m 1 = 0 := by
      by_contra h
      obtain ⟨h₁, hm, h₂⟩ := count_support h
      by_cases he : m = 1
      · exact hex (Prod.ext (h₂ he) he)
      · omega
    rw [hem, zchoose_zero (a := (n : ℤ) - m - 1) (b := (m : ℤ) - 2) (by omega), mul_zero]

end MetaMathlibExt

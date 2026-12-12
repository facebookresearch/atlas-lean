/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Hooks of prescribed length in a fixed column

A square `(r, m)` with arm `l - 1` and leg `k - l` splits the parts of a partition into the
`r - 1` parts above row `r`, which are at least `m + l - 1`, the part `m + l - 1` of row `r`, the
`k - l` parts below it between `m` and `m + l - 1`, and the parts smaller than `m`. Counting the
first and last pieces by multiplicities and the middle one by a symmetric power gives finite
approximations to two inverse Pochhammer factors and a Gaussian binomial, summed over all rows.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 4 (`integers-2025-A28-thm-4`).
-/

namespace MetaMathlibExt

namespace columnHook_size_genFun

open Finset PowerSeries MathlibExt

/-! ### Rows of a partition read from its sorted parts -/

private theorem sorted_filter_length (l : List ℕ) (hl : l.Pairwise (· ≥ ·))
    (s j : ℕ) (hs : 1 ≤ s) (hlen : s ≤ l.length) :
    s ≤ (l.filter (fun x => decide (j ≤ x))).length ↔
      j ≤ l[s - 1]'(by omega) := by
  induction l generalizing s with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    by_cases hj : j ≤ a
    · cases s with
      | zero => omega
      | succ s =>
        cases s with
        | zero => simp [hj]
        | succ s =>
          simpa [hj] using ih hl (s + 1) (by omega) (by simpa using hlen)
    · have he : l.filter (fun x => decide (j ≤ x)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx hxj =>
          hj ((of_decide_eq_true hxj).trans (ha x hx))
      have hn : ¬ j ≤ (a :: l)[s - 1]'(by omega) := by
        intro hjx
        exact hj (hjx.trans (by
          cases s with
          | zero => omega
          | succ s =>
            cases s with
            | zero => simp
            | succ s =>
              exact ha _ (List.getElem_mem (by simp only [List.length_cons] at hlen; omega))))
      simp [hj, he, hn, Nat.ne_of_gt hs]

private theorem row_eq_sorted (n s : ℕ) (p : n.Partition) (hs : 1 ≤ s)
    (hlen : s ≤ p.parts.card) :
    partitionRowLen p s =
      (p.parts.sort (· ≥ ·))[s - 1]'(by simpa using (by omega : s - 1 < p.parts.card)) := by
  let l := p.parts.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have hls : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hslen : s ≤ l.length := by simpa [← hl] using hlen
  have ha : l[s - 1]'(by omega) ≤ n :=
    Nat.Partition.le_of_mem_parts (p := p) (by rw [← hl]; exact List.getElem_mem _)
  have he : ((Finset.Icc 1 n).filter (fun j => s ≤ partitionColLen p j)) =
      Finset.Icc 1 (l[s - 1]'(by omega)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [partitionColLen, ← hl, Multiset.filter_coe, Multiset.coe_card,
      sorted_filter_length l hls s j hs hslen]
    omega
  rw [partitionRowLen, he, Nat.card_Icc]
  dsimp [l]

private theorem row_card_bound (n s : ℕ) (p : n.Partition)
    (hrow : 1 ≤ partitionRowLen p s) : s ≤ p.parts.card := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hrow
  have hjs := (Finset.mem_filter.mp hj).2
  exact hjs.trans (Multiset.card_le_card (Multiset.filter_le _ _))

private theorem partition_card_bound (n : ℕ) (p : n.Partition) : p.parts.card ≤ n := by
  let l := p.parts.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have h := List.length_le_sum_of_one_le l (fun x hx => p.parts_pos (by rw [← hl]; exact hx))
  simpa only [← Multiset.coe_card, ← Multiset.sum_coe, hl, p.parts_sum] using h

/-- A square `(s, m)` of the Young diagram has at least `s` squares in its column. -/
private theorem le_col_of_le_row (n s m : ℕ) (p : n.Partition) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (h : m ≤ partitionRowLen p s) : s ≤ partitionColLen p m := by
  have hlen := row_card_bound n s p (hm.trans h)
  have hr := row_eq_sorted n s p hs hlen
  rw [partitionColLen, ← Multiset.sort_eq p.parts (· ≥ ·), Multiset.filter_coe,
    Multiset.coe_card]
  exact (sorted_filter_length _ (Multiset.pairwise_sort _ _) s m hs
    (by simpa using hlen)).mpr (by simpa [hr] using h)

/-! ### Parts given by multiplicities -/

/-- The multiset with the part `b + i` repeated `c i` times for every `i < j`. -/
private def mParts (j b : ℕ) (c : Fin j → ℕ) : Multiset ℕ :=
  ∑ i : Fin j, Multiset.replicate (c i) (b + i)

private theorem mem_mParts {j b : ℕ} {c : Fin j → ℕ} {x : ℕ} (hx : x ∈ mParts j b c) :
    b ≤ x ∧ x < b + j := by
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
  have hi' := Multiset.eq_of_mem_replicate hi
  have := i.isLt
  omega

private theorem count_mParts (j b : ℕ) (c : Fin j → ℕ) (i : Fin j) :
    (mParts j b c).count (b + i) = c i := by
  have hinj : Function.Injective (fun i : Fin j => b + (i : ℕ)) := by
    intro i i' he
    apply Fin.ext
    change b + (i : ℕ) = b + (i' : ℕ) at he
    omega
  simp only [mParts, Multiset.count_sum', Multiset.count_replicate, hinj.eq_iff]
  simp

private theorem card_mParts (j b : ℕ) (c : Fin j → ℕ) :
    (mParts j b c).card = ∑ i, c i := by
  simp [mParts, Multiset.card_sum]

private theorem sum_mParts (j b : ℕ) (c : Fin j → ℕ) :
    (mParts j b c).sum = ∑ i : Fin j, (b + i) * c i := by
  simp [mParts, Multiset.sum_sum, Multiset.sum_replicate, mul_comm]

private theorem mParts_counts (j b : ℕ) (S : Multiset ℕ)
    (hS : ∀ x ∈ S, b ≤ x ∧ x < b + j) :
    mParts j b (fun i => S.count (b + i)) = S := by
  apply Multiset.ext.mpr
  intro x
  by_cases hi : ∃ i : Fin j, b + (i : ℕ) = x
  · obtain ⟨i, rfl⟩ := hi
    exact count_mParts j b _ i
  · have hns : x ∉ S := by
      intro hx
      obtain ⟨h1, h2⟩ := hS x hx
      exact hi ⟨⟨x - b, by omega⟩, by dsimp; omega⟩
    have hnc : x ∉ mParts j b (fun i => S.count (b + i)) := by
      intro hx
      obtain ⟨i, _, hi'⟩ := Multiset.mem_sum.mp hx
      exact hi ⟨i, (Multiset.eq_of_mem_replicate hi').symm⟩
    simp [Multiset.count_eq_zero_of_notMem hns, Multiset.count_eq_zero_of_notMem hnc]

/-! ### Bounded symmetric powers and Gaussian binomials -/

private theorem sym_range_split (r w : ℕ) :
    (range (w + 2)).sym (r + 1) =
      ((range (w + 2)).sym r).image (Sym.cons 0) ∪
        ((range (w + 1)).sym (r + 1)).image (Sym.map (· + 1)) := by
  ext s
  constructor
  · intro hs
    have hb := mem_sym_iff.mp hs
    by_cases h0 : 0 ∈ s
    · obtain ⟨t, rfl⟩ := Sym.exists_cons_of_mem h0
      exact mem_union_left _ (mem_image.mpr ⟨t,
        mem_sym_iff.mpr (fun a ha => hb a (Sym.mem_cons_of_mem ha)), rfl⟩)
    · let t := s.map (· - 1)
      have ht : t ∈ (range (w + 1)).sym (r + 1) := by
        apply mem_sym_iff.mpr
        intro a ha
        obtain ⟨b, hb', rfl⟩ := Sym.mem_map.mp ha
        have hbw := mem_range.mp (hb b hb')
        have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb')
        apply mem_range.mpr
        omega
      have he : t.map (· + 1) = s := by
        rw [Sym.map_map]
        apply (Sym.map_congr (g := id) ?_).trans (Sym.map_id _)
        intro a ha
        have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
        dsimp [Function.comp_def]
        omega
      exact mem_union_right _ (mem_image.mpr ⟨t, ht, he⟩)
  · intro hs
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      apply mem_sym_iff.mpr
      intro a ha
      rcases Sym.mem_cons.mp ha with rfl | ha
      · simp
      · exact mem_sym_iff.mp ht a ha
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      apply mem_sym_iff.mpr
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Sym.mem_map.mp ha
      have := mem_range.mp (mem_sym_iff.mp ht b hb)
      apply mem_range.mpr
      omega

private theorem sym_range_split_disjoint (r w : ℕ) :
    Disjoint (((range (w + 2)).sym r).image (Sym.cons 0))
      (((range (w + 1)).sym (r + 1)).image (Sym.map (· + 1))) := by
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨u, _, rfl⟩ := mem_image.mp hs
  obtain ⟨v, _, hv⟩ := mem_image.mp ht
  have hz : 0 ∈ v.map (· + 1) := hv ▸ Sym.mem_cons_self 0 u
  obtain ⟨a, _, ha⟩ := Sym.mem_map.mp hz
  omega

private theorem sum_sym_range (q : ℚ⟦X⟧) (r w : ℕ) :
    ∑ t ∈ (range (w + 1)).sym r, q ^ (t : Multiset ℕ).sum =
      gaussBinom q (r + w) r := by
  induction r generalizing w with
  | zero =>
    simp only [sym_zero, sum_singleton, Nat.zero_add, gaussBinom_zero_right]
    change q ^ 0 = 1
    simp
  | succ r ihr =>
    induction w with
    | zero =>
      simp only [Nat.zero_add, Nat.add_zero, range_one, sym_singleton, sum_singleton,
        Sym.coe_replicate, Multiset.sum_replicate, nsmul_zero, pow_zero, gaussBinom_self]
    | succ w ihw =>
      rw [show w + 1 + 1 = w + 2 by omega, sym_range_split,
        sum_union (sym_range_split_disjoint r w), sum_image, sum_image]
      · have hshift (t : Sym ℕ (r + 1)) :
            (t.map (· + 1) : Multiset ℕ).sum = (t : Multiset ℕ).sum + (r + 1) := by
          change (Multiset.map (fun x => x + 1) (t : Multiset ℕ)).sum = _
          rw [Multiset.sum_map_add]
          change (Multiset.map id (t : Multiset ℕ)).sum +
            (Multiset.map (Function.const ℕ 1) (t : Multiset ℕ)).sum = _
          simp [Nat.add_comm]
        simp only [Sym.coe_cons, Multiset.sum_cons, zero_add, hshift, pow_add, ← sum_mul]
        rw [ihr, ihw, show r + 1 + (w + 1) = (r + w + 1) + 1 by omega,
          gaussBinom_succ_succ]
        rw [show r + (w + 1) = r + w + 1 by omega, show r + 1 + w = r + w + 1 by omega,
          mul_comm]
        rw [← pow_add]
      · exact (Sym.map_injective (fun _ _ h => Nat.add_right_cancel h) _).injOn
      · intro a _ b _ hab
        exact (Sym.cons_inj_right 0 a b).mp hab

/-! ### Shapes around a square of the column -/

/-- Multiplicities of the parts `a, …, a + n` above the row, the parts below it in column `m`
shifted down by `m`, and multiplicities of the parts `1, …, j` smaller than `m = j + 1`. -/
private abbrev Shape (n t j : ℕ) := (Fin (n + 1) → ℕ) × Sym ℕ t × (Fin j → ℕ)

private def shapes (n t j w : ℕ) : Finset (Shape n t j) :=
  Fintype.piFinset (fun _ : Fin (n + 1) => range (n + 1)) ×ˢ
    ((range (w + 1)).sym t ×ˢ Fintype.piFinset (fun _ : Fin j => range (n + 1)))

private def shapeParts (n t j a m : ℕ) (z : Shape n t j) : Multiset ℕ :=
  mParts (n + 1) a z.1 + {a} + (z.2.1 : Multiset ℕ).map (· + m) + mParts j 1 z.2.2

private theorem shapeParts_sum (n t j a m : ℕ) (z : Shape n t j) :
    (shapeParts n t j a m z).sum =
      a + t * m + ∑ i : Fin (n + 1), (a + i) * z.1 i + (z.2.1 : Multiset ℕ).sum +
        ∑ i : Fin j, (1 + i) * z.2.2 i := by
  have hu (y : Multiset ℕ) (b : ℕ) : (y.map (· + b)).sum = y.sum + y.card * b := by
    rw [Multiset.sum_map_add]
    change (y.map id).sum + (y.map (Function.const ℕ b)).sum = _
    rw [Multiset.map_id, Multiset.map_const, Multiset.sum_replicate, nsmul_eq_mul]
    rfl
  simp only [shapeParts, Multiset.sum_add, Multiset.sum_singleton, hu, Sym.card_coe, sum_mParts]
  ring

private theorem shapeParts_pos {n t j a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) (z : Shape n t j) :
    ∀ x ∈ shapeParts n t j a m z, 0 < x := by
  intro x hx
  simp only [shapeParts, Multiset.mem_add, Multiset.mem_singleton] at hx
  rcases hx with ((hx | rfl) | hx) | hx
  · have := (mem_mParts hx).1
    omega
  · omega
  · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    omega
  · have := (mem_mParts hx).1
    omega

private theorem shapeParts_row_col {n t j a m w : ℕ} (hj : j + 1 = m)
    (ha : a = m + w) {z : Shape n t j} (hz : z ∈ shapes n t j w) (p : n.Partition)
    (hp : p.parts = shapeParts n t j a m z) :
    partitionRowLen p ((∑ i, z.1 i) + 1) = a ∧
      partitionColLen p m = (∑ i, z.1 i) + 1 + t := by
  simp only [shapes, Finset.mem_product] at hz
  obtain ⟨_, hv, _⟩ := hz
  let d := ∑ i, z.1 i
  let U := mParts (n + 1) a z.1
  let V := (z.2.1 : Multiset ℕ).map (· + m)
  let C := mParts j 1 z.2.2
  have hU (x : ℕ) (hx : x ∈ U) : a ≤ x := (mem_mParts hx).1
  have hV (x : ℕ) (hx : x ∈ V) : m ≤ x ∧ x ≤ a := by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    have hiw := Finset.mem_range.mp (Finset.mem_sym_iff.mp hv i hi)
    omega
  have hC (x : ℕ) (hx : x ∈ C) : x < m := by
    have h := (mem_mParts hx).2
    omega
  have hma : m ≤ a := by omega
  have hparts : p.parts = U + {a} + V + C := hp
  have han : a ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts])
  have huCard : U.card = d := card_mParts _ _ _
  have hcol : partitionColLen p m = d + 1 + t := by
    unfold partitionColLen
    rw [hparts]
    simp only [Multiset.filter_add, Multiset.filter_singleton, ite_eq_left hma]
    rw [Multiset.filter_eq_self.mpr (fun x hx => hma.trans (hU x hx)),
      Multiset.filter_eq_self.mpr (fun x hx => (hV x hx).1),
      Multiset.filter_eq_nil.mpr (fun x hx => (hC x hx).not_ge)]
    simp [V, huCard, Nat.add_assoc]
  have hrows : ((Finset.Icc 1 n).filter (fun q => d + 1 ≤ partitionColLen p q)) =
      Finset.Icc 1 a := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    unfold partitionColLen
    rw [hparts, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add]
    by_cases hq : q ≤ a
    · rw [Multiset.filter_eq_self.mpr (fun x hx => hq.trans (hU x hx))]
      simp only [Multiset.filter_singleton, ite_eq_left hq, Multiset.card_add,
        Multiset.card_singleton]
      rw [huCard]
      omega
    · have hVq : V.filter (q ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx hqx => hq (hqx.trans (hV x hx).2))
      have hCq : C.filter (q ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx hqx => hq (hqx.trans ((hC x hx).le.trans hma)))
      rw [hVq, hCq]
      simp only [Multiset.filter_singleton, ite_eq_right hq, Multiset.card_add,
        show (∅ : Multiset ℕ).card = 0 from rfl, add_zero]
      have hqCard : (U.filter (q ≤ ·)).card ≤ d := by
        simpa [huCard] using Multiset.card_le_card (Multiset.filter_le (q ≤ ·) U)
      omega
  exact ⟨by rw [partitionRowLen, hrows, Nat.card_Icc]; omega, hcol⟩

private theorem upper_split_unique (a : ℕ) (U V U' V' : Multiset ℕ)
    (hu : ∀ x ∈ U, a ≤ x) (hv : ∀ x ∈ V, x ≤ a)
    (hu' : ∀ x ∈ U', a ≤ x) (hv' : ∀ x ∈ V', x ≤ a)
    (hc : U.card = U'.card) (he : U + V = U' + V') : U = U' ∧ V = V' := by
  have hgt : U.filter (a < ·) = U'.filter (a < ·) := by
    have h := congrArg (Multiset.filter (a < ·)) he
    simpa only [Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun x hx => (hv x hx).not_gt),
      Multiset.filter_eq_nil.mpr (fun x hx => (hv' x hx).not_gt), Multiset.add_zero] using h
  have hneq : U.filter (· ≠ a) = U'.filter (· ≠ a) := by
    have h1 : U.filter (· ≠ a) = U.filter (a < ·) :=
      Multiset.filter_congr (fun x hx => by have := hu x hx; omega)
    have h2 : U'.filter (· ≠ a) = U'.filter (a < ·) :=
      Multiset.filter_congr (fun x hx => by have := hu' x hx; omega)
    rw [h1, h2, hgt]
  have hcount : U.count a = U'.count a := by
    have hU := congrArg Multiset.card (Multiset.filter_add_not (· = a) U)
    have hU' := congrArg Multiset.card (Multiset.filter_add_not (· = a) U')
    simp only [Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate] at hU hU'
    change U.count a + (U.filter (· ≠ a)).card = U.card at hU
    change U'.count a + (U'.filter (· ≠ a)).card = U'.card at hU'
    rw [hneq] at hU
    omega
  have hUU : U = U' := by
    rw [← Multiset.filter_add_not (· = a) U, ← Multiset.filter_add_not (· = a) U',
      Multiset.filter_eq', Multiset.filter_eq', hcount, hneq]
  exact ⟨hUU, by simpa [hUU] using he⟩

private theorem shapeParts_small {n t j a m w : ℕ} (hj : j + 1 = m) (ha : a = m + w)
    (z : Shape n t j) : (shapeParts n t j a m z).filter (· < m) = mParts j 1 z.2.2 := by
  have hau : (mParts (n + 1) a z.1).filter (· < m) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx hxm
    have := (mem_mParts hx).1
    omega
  have hav : ((z.2.1 : Multiset ℕ).map (· + m)).filter (· < m) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx hxm
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have has : (mParts j 1 z.2.2).filter (· < m) = mParts j 1 z.2.2 :=
    Multiset.filter_eq_self.mpr (fun x hx => by have := (mem_mParts hx).2; omega)
  simp only [shapeParts, Multiset.filter_add, hau, hav, has, Multiset.zero_add,
    Multiset.add_zero, Multiset.filter_singleton, ite_eq_right (show ¬ a < m by omega)]
  change (0 : Multiset ℕ) + mParts j 1 z.2.2 = _
  exact zero_add _

private theorem shape_injective {n t j a m w : ℕ} (hj : j + 1 = m) (ha : a = m + w)
    {z z' : Shape n t j} (hz : z ∈ shapes n t j w) (hz' : z' ∈ shapes n t j w)
    (he : shapeParts n t j a m z = shapeParts n t j a m z')
    (hd : ∑ i, z.1 i = ∑ i, z'.1 i) : z = z' := by
  have hC := congrArg (Multiset.filter (· < m)) he
  rw [shapeParts_small hj ha, shapeParts_small hj ha] at hC
  have hL : mParts (n + 1) a z.1 + (z.2.1 : Multiset ℕ).map (· + m) =
      mParts (n + 1) a z'.1 + (z'.2.1 : Multiset ℕ).map (· + m) := by
    apply add_right_cancel (b := ({a} : Multiset ℕ))
    apply add_right_cancel (b := mParts j 1 z'.2.2)
    simpa only [shapeParts, hC, add_assoc, add_comm, add_left_comm] using he
  have hv (z : Shape n t j) (hz : z ∈ shapes n t j w) (x : ℕ)
      (hx : x ∈ (z.2.1 : Multiset ℕ).map (· + m)) : x ≤ a := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have hzy := Finset.mem_sym_iff.mp ((Finset.mem_product.mp
      (Finset.mem_product.mp hz).2).1) y hy
    have := Finset.mem_range.mp hzy
    omega
  obtain ⟨hU, hV⟩ := upper_split_unique a _ _ _ _ (fun x hx => (mem_mParts hx).1) (hv z hz)
    (fun x hx => (mem_mParts hx).1) (hv z' hz') (by rw [card_mParts, card_mParts, hd]) hL
  apply Prod.ext
  · funext i
    have hi := congrArg (Multiset.count (a + (i : ℕ))) hU
    simpa only [count_mParts] using hi
  · apply Prod.ext
    · exact Sym.coe_injective ((Multiset.map_injective (add_left_injective m)) hV)
    · funext i
      have hi := congrArg (Multiset.count (1 + (i : ℕ))) hC
      simpa only [count_mParts] using hi

private theorem exists_shape {n t j a m w : ℕ} (hm : 1 ≤ m) (hj : j + 1 = m) (ha : a = m + w)
    (p : n.Partition) (s : ℕ) (hs : 1 ≤ s) (hr : partitionRowLen p s = a)
    (hc : partitionColLen p m = s + t) :
    ∃ z ∈ shapes n t j w, p.parts = shapeParts n t j a m z ∧ (∑ i, z.1 i) + 1 = s := by
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  have hma : m ≤ a := by omega
  have hlen := row_card_bound n (d + 1) p (by omega)
  let l := p.parts.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have hdl : d < l.length := by have := hlen; simp [← hl] at this; omega
  have hat : l[d] = a := by
    have h := row_eq_sorted n (d + 1) p (by omega) hlen
    simpa only [hr, Nat.add_sub_cancel] using h.symm
  let u := l.take d
  let v := l.drop (d + 1)
  have hsplit : u ++ a :: v = l := by
    change l.take d ++ a :: l.drop (d + 1) = l
    rw [← hat, List.getElem_cons_drop hdl]
    exact List.take_append_drop d l
  have hparts : p.parts = ↑(u ++ a :: v) := by rw [hsplit, hl]
  have hparts' : p.parts = (↑u : Multiset ℕ) + a ::ₘ (↑v : Multiset ℕ) := hparts
  have hsorted : (u ++ a :: v).Pairwise (· ≥ ·) :=
    hsplit ▸ Multiset.pairwise_sort p.parts (· ≥ ·)
  obtain ⟨_, htail, huv⟩ := List.pairwise_append.mp hsorted
  obtain ⟨hva, _⟩ := List.pairwise_cons.mp htail
  have hua (x : ℕ) (hx : x ∈ u) : a ≤ x := huv x hx a List.mem_cons_self
  have huc : u.length = d := by simp [u, Nat.min_eq_left hdl.le]
  let large := (↑v : Multiset ℕ).filter (m ≤ ·)
  let small := p.parts.filter (· < m)
  have hsc : small = (↑v : Multiset ℕ).filter (· < m) := by
    change p.parts.filter (· < m) = _
    rw [hparts']
    simp only [Multiset.filter_add, Multiset.filter_cons, ite_eq_right (show ¬ a < m by omega)]
    have huf : (↑u : Multiset ℕ).filter (· < m) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx hxm => (hua x hx).not_gt (hxm.trans_le hma))
    rw [huf]
    exact zero_add _
  have hlc : large.card = t := by
    rw [partitionColLen, hparts'] at hc
    simp only [Multiset.filter_add,
      Multiset.filter_cons, ite_eq_left hma, Multiset.card_add] at hc
    have huf : (↑u : Multiset ℕ).filter (m ≤ ·) = ↑u :=
      Multiset.filter_eq_self.mpr (fun x hx => hma.trans (hua x hx))
    rw [huf, Multiset.coe_card, huc] at hc
    simp only [Multiset.card_singleton] at hc
    change ((↑v : Multiset ℕ).filter (m ≤ ·)).card = t
    omega
  have hpcard := partition_card_bound n p
  have hun (x : ℕ) (hx : x ∈ u) : x ≤ n :=
    Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts, hx])
  let c : Fin (n + 1) → ℕ := fun i => (↑u : Multiset ℕ).count (a + i)
  let V : Sym ℕ t := ⟨large.map (· - m), by simp [hlc]⟩
  let e : Fin j → ℕ := fun i => small.count (1 + (i : ℕ))
  have hcu : mParts (n + 1) a c = ↑u := by
    apply mParts_counts
    intro x hx
    have := hun x hx
    exact ⟨hua x hx, by omega⟩
  have hcc : c ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.range (n + 1)) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    have h := Multiset.count_le_card (a + (i : ℕ)) (↑u : Multiset ℕ)
    rw [Multiset.coe_card, huc] at h
    dsimp [c]
    omega
  have hvl (x : ℕ) (hx : x ∈ large) : m ≤ x ∧ x ≤ a := by
    obtain ⟨hxv, hxm⟩ := Multiset.mem_filter.mp hx
    exact ⟨hxm, hva x hxv⟩
  have hv : V ∈ (Finset.range (w + 1)).sym t := by
    apply Finset.mem_sym_iff.mpr
    intro x hx
    change x ∈ large.map (· - m) at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨_, hya⟩ := hvl y hy
    apply Finset.mem_range.mpr
    omega
  have hce : e ∈ Fintype.piFinset (fun _ : Fin j => Finset.range (n + 1)) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    have h := (Multiset.count_le_card (1 + (i : ℕ)) small).trans
      (Multiset.card_le_card (Multiset.filter_le (· < m) p.parts))
    dsimp [e]
    omega
  have hs : mParts j 1 e = small := by
    apply mParts_counts
    intro x hx
    obtain ⟨hxp, hxm⟩ := Multiset.mem_filter.mp hx
    have := p.parts_pos hxp
    exact ⟨this, by omega⟩
  have hV : (V : Multiset ℕ).map (· + m) = large := by
    change (large.map (· - m)).map (· + m) = _
    rw [Multiset.map_map]
    apply (Multiset.map_congr rfl ?_).trans (Multiset.map_id _)
    intro x hx
    have := (hvl x hx).1
    dsimp [Function.comp_def]
    omega
  have hvs : large + small = (↑v : Multiset ℕ) := by
    rw [hsc]
    simpa only [large, Nat.not_le] using Multiset.filter_add_not (m ≤ ·) (↑v : Multiset ℕ)
  refine ⟨(c, V, e), Finset.mem_product.mpr ⟨hcc, Finset.mem_product.mpr ⟨hv, hce⟩⟩, ?_, ?_⟩
  · rw [shapeParts, hcu, hV, hs, add_assoc, hvs]
    simpa only [add_assoc, Multiset.singleton_add] using hparts'
  · have h := card_mParts (n + 1) a c
    rw [hcu, Multiset.coe_card, huc] at h
    change (∑ i, c i) + 1 = d + 1
    omega

/-! ### Weighted counts -/

/-- `∏_{i < j} ∑_{c ≤ n} q^{(b + i) c}`, which agrees with `1 / ∏_{i < j} (1 - q^{b + i})`
below degree `n + 1` when `b ≥ 1`. -/
private noncomputable def geomGF (n j b : ℕ) : ℚ⟦X⟧ :=
  ∏ i : Fin j, ∑ c ∈ Finset.range (n + 1), X ^ ((b + (i : ℕ)) * c)

private theorem weighted_shapes (n t j w a m : ℕ) :
    ∑ z ∈ shapes n t j w, (X : ℚ⟦X⟧) ^ (shapeParts n t j a m z).sum =
      X ^ (a + t * m) * geomGF n (n + 1) a * gaussBinom X (t + w) t * geomGF n j 1 := by
  have hw (c : Fin (n + 1) → ℕ) (v : Sym ℕ t) (e : Fin j → ℕ) :
      (X : ℚ⟦X⟧) ^ (shapeParts n t j a m (c, v, e)).sum =
        X ^ (a + t * m) * (∏ i : Fin (n + 1), X ^ ((a + (i : ℕ)) * c i)) *
          X ^ (v : Multiset ℕ).sum * ∏ i : Fin j, X ^ ((1 + (i : ℕ)) * e i) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, shapeParts_sum]
    simp only [pow_add]
  simp only [shapes, Finset.sum_product, hw]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_sym_range, geomGF]
  rw [Finset.sum_prod_piFinset (Finset.range (n + 1))
      (fun i : Fin j => fun c => (X : ℚ⟦X⟧) ^ ((1 + (i : ℕ)) * c)),
    Finset.sum_prod_piFinset (Finset.range (n + 1))
      (fun i : Fin (n + 1) => fun c => (X : ℚ⟦X⟧) ^ ((a + (i : ℕ)) * c))]

private theorem count_slice (n m k l : ℕ) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    ((((Finset.univ : Finset n.Partition) ×ˢ Finset.Icc 1 n).filter (fun ps =>
        partitionRowLen ps.1 ps.2 = m + l - 1 ∧
          partitionColLen ps.1 m = ps.2 + (k - l))).card : ℚ) =
      coeff n (∑ z ∈ shapes n (k - l) (m - 1) (l - 1),
        (X : ℚ⟦X⟧) ^ (shapeParts n (k - l) (m - 1) (m + l - 1) m z).sum) := by
  have hj : m - 1 + 1 = m := by omega
  have ha : m + l - 1 = m + (l - 1) := by omega
  let a := m + l - 1
  have haval : a = m + l - 1 := rfl
  let S := (shapes n (k - l) (m - 1) (l - 1)).filter
    (fun z => n = (shapeParts n (k - l) (m - 1) a m z).sum)
  let Q := ((Finset.univ : Finset n.Partition) ×ˢ Finset.Icc 1 n).filter (fun ps =>
    partitionRowLen ps.1 ps.2 = m + l - 1 ∧ partitionColLen ps.1 m = ps.2 + (k - l))
  let assemble (z : Shape n (k - l) (m - 1)) (hz : z ∈ S) : n.Partition × ℕ :=
    (⟨shapeParts n (k - l) (m - 1) a m z, fun hx => shapeParts_pos (by omega) hm z _ hx,
      (Finset.mem_filter.mp hz).2.symm⟩, (∑ i, z.1 i) + 1)
  have hcard : S.card = Q.card := by
    apply Finset.card_bij assemble
    · intro z hz
      have hz' := (Finset.mem_filter.mp hz).1
      let p := (assemble z hz).1
      have hp : p.parts = shapeParts n (k - l) (m - 1) a m z := rfl
      obtain ⟨hr, hc⟩ := shapeParts_row_col hj ha hz' p hp
      have hrow : 1 ≤ partitionRowLen p ((∑ i, z.1 i) + 1) := by omega
      have hn := (row_card_bound n _ p hrow).trans (partition_card_bound n p)
      have hs1 : (assemble z hz).2 ∈ Finset.Icc 1 n :=
        Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, hn⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hs1⟩, hr, hc⟩
    · intro z hz z' hz' he
      have h1 := congrArg (fun q : n.Partition × ℕ => q.1.parts) he
      have h2 := congrArg Prod.snd he
      exact shape_injective hj ha (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz').1 h1
        (by simpa [assemble] using h2)
    · rintro ⟨p, s⟩ hp
      obtain ⟨hps, hr, hc⟩ := Finset.mem_filter.mp hp
      have hs := (Finset.mem_Icc.mp (Finset.mem_product.mp hps).2).1
      obtain ⟨z, hz, he, hzs⟩ := exists_shape hm hj ha p s hs hr hc
      have hn : n = (shapeParts n (k - l) (m - 1) a m z).sum := by rw [← he, p.parts_sum]
      exact ⟨z, Finset.mem_filter.mpr ⟨hz, hn⟩, Prod.ext (Nat.Partition.ext he.symm) hzs⟩
  have hcoeff : (S.card : ℚ) = coeff n (∑ z ∈ shapes n (k - l) (m - 1) (l - 1),
      (X : ℚ⟦X⟧) ^ (shapeParts n (k - l) (m - 1) a m z).sum) := by
    rw [map_sum]
    exact (Finset.sum_boole (R := ℚ) (fun z => n = (shapeParts n (k - l) (m - 1) a m z).sum)
      (shapes n (k - l) (m - 1) (l - 1))).symm.trans (by simp only [coeff_X_pow])
  change (Q.card : ℚ) = _
  rw [← hcard, hcoeff]

/-! ### Rows of every hook of length `k` in column `m` -/

private theorem count_eq_sum_slices (n m k : ℕ) (hm : 1 ≤ m) :
    (∑ p : n.Partition, ((Finset.Icc 1 n).filter (fun s =>
        m ≤ partitionRowLen p s ∧ partitionHookLength p s m = k)).card) =
      ∑ l ∈ Finset.Icc 1 k,
        (((Finset.univ : Finset n.Partition) ×ˢ Finset.Icc 1 n).filter (fun ps =>
          partitionRowLen ps.1 ps.2 = m + l - 1 ∧
            partitionColLen ps.1 m = ps.2 + (k - l))).card := by
  let T := (Finset.univ : Finset n.Partition) ×ˢ Finset.Icc 1 n
  let R := T.filter (fun ps =>
    m ≤ partitionRowLen ps.1 ps.2 ∧ partitionHookLength ps.1 ps.2 m = k)
  have hR : (∑ p : n.Partition, ((Finset.Icc 1 n).filter (fun s =>
      m ≤ partitionRowLen p s ∧ partitionHookLength p s m = k)).card) = R.card := by
    simp only [R, T, Finset.card_filter, Finset.sum_product]
  let f : n.Partition × ℕ → ℕ := fun ps => partitionRowLen ps.1 ps.2 + 1 - m
  have hmap : Set.MapsTo f R (Finset.Icc 1 k) := by
    rintro ⟨p, s⟩ hps
    obtain ⟨hps, hr, hk⟩ := Finset.mem_filter.mp hps
    change m ≤ partitionRowLen p s at hr
    change partitionHookLength p s m = k at hk
    have hs := (Finset.mem_Icc.mp (Finset.mem_product.mp hps).2).1
    have hcol := le_col_of_le_row n s m p hs hm hr
    unfold partitionHookLength at hk
    apply Finset.mem_Icc.mpr
    dsimp [f]
    omega
  rw [hR, Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
  congr 1
  ext ⟨p, s⟩
  simp only [R, T, f, Finset.mem_filter]
  change ((p, s) ∈ T ∧ m ≤ partitionRowLen p s ∧ partitionHookLength p s m = k) ∧
      partitionRowLen p s + 1 - m = l ↔
    (p, s) ∈ T ∧ partitionRowLen p s = m + l - 1 ∧ partitionColLen p m = s + (k - l)
  constructor
  · rintro ⟨⟨hps, hr, hk⟩, hf⟩
    unfold partitionHookLength at hk
    refine ⟨hps, by omega, by omega⟩
  · rintro ⟨hps, hr, hc⟩
    refine ⟨⟨hps, by omega, ?_⟩, by omega⟩
    unfold partitionHookLength
    omega

/-! ### Clearing the denominators below degree `n + 1` -/

private theorem qPochFin_add (c N : ℕ) :
    qPochFin (X : ℚ⟦X⟧) c * ∏ i ∈ Finset.range N, (1 - X ^ (c + 1 + i)) =
      qPochFin X (c + N) := by
  rw [qPochFin, qPochFin, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.add_right_comm]

private theorem coeff_slice (n m k l : ℕ) (hm : 1 ≤ m) (hl : 1 ≤ l) (hlk : l ≤ k) :
    coeff n (X ^ (m + l - 1 + (k - l) * m) * geomGF n (n + 1) (m + l - 1) *
        gaussBinom X (k - l + (l - 1)) (k - l) * geomGF n (m - 1) 1) =
      coeff n ((∏ i ∈ Finset.range (n + 1), (1 - (X : ℚ⟦X⟧) ^ (k + i)))⁻¹ *
        (X ^ (k * m - (l - 1) * (m - 1)) * (∏ i ∈ Finset.range (l - 1), (1 - X ^ (m + i))) *
          (qPochFin X (l - 1) * qPochFin X (k - l))⁻¹)) := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hX : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have low_coeff (x y : ℚ⟦X⟧) (h : F x = F y) : coeff n x = coeff n y := by
    have hdvd : X ^ (n + 1) ∣ x - y := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
    simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hdvd n (by omega)
  -- Finite Pochhammer products are eventually constant below degree `n + 1`.
  have hstable (N : ℕ) (hN : n ≤ N) : F (qPochFin X N) = F (qPochFin X n) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, qPochFin_succ, map_mul, ih (by omega), map_sub, map_one, map_pow,
        pow_eq_zero_of_le (show n + 1 ≤ n + d + 1 by omega) hX, sub_zero, mul_one]
  -- A finite geometric product inverts its Pochhammer product below degree `n + 1`.
  have hgeom (j b : ℕ) (hb : 1 ≤ b) :
      F ((∏ i ∈ Finset.range j, (1 - X ^ (b + i))) * geomGF n j b) = 1 := by
    rw [← Fin.prod_univ_eq_prod_range, geomGF, ← Finset.prod_mul_distrib, map_prod]
    apply Finset.prod_eq_one
    intro i _
    simp only [map_mul, map_sub, map_one, map_sum, map_pow, pow_mul]
    have hkill : (F X ^ (b + (i : ℕ))) ^ (n + 1) = 0 := by
      rw [← pow_mul]
      apply pow_eq_zero_of_le _ hX
      have hle := Nat.mul_le_mul_right (n + 1) (show 1 ≤ b + (i : ℕ) by omega)
      omega
    have hg := geom_sum_mul (F X ^ (b + (i : ℕ))) (n + 1)
    rw [hkill] at hg
    linear_combination -hg
  have hexp : m + l - 1 + (k - l) * m = k * m - (l - 1) * (m - 1) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hlk
    simp only [Nat.add_sub_cancel_left]
    have h : (1 + l' + t) * (1 + m') = (1 + m' + (1 + l') - 1 + t * (1 + m')) + l' * m' := by
      rw [show 1 + m' + (1 + l') - 1 = 1 + m' + l' by omega]
      ring
    omega
  rw [hexp]
  apply low_coeff
  let a := m + l - 1
  let Ea : ℚ⟦X⟧ := ∏ i ∈ Finset.range (n + 1), (1 - X ^ (a + i))
  let Ek : ℚ⟦X⟧ := ∏ i ∈ Finset.range (n + 1), (1 - X ^ (k + i))
  let Mp : ℚ⟦X⟧ := ∏ i ∈ Finset.range (l - 1), (1 - X ^ (m + i))
  let QQ : ℚ⟦X⟧ := qPochFin X (l - 1) * qPochFin X (k - l)
  let G : ℚ⟦X⟧ := gaussBinom X (k - l + (l - 1)) (k - l)
  let D : ℚ⟦X⟧ := Ea * qPochFin X (m - 1) * QQ * Ek
  have hcE (b : ℕ) (hb : 1 ≤ b) :
      constantCoeff (∏ i ∈ Finset.range (n + 1), (1 - (X : ℚ⟦X⟧) ^ (b + i))) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro i _
    simp
    omega
  have hcQ (j : ℕ) : constantCoeff (qPochFin (X : ℚ⟦X⟧) j) = 1 := by
    simp [qPochFin, map_prod]
  have hEk : Ek⁻¹ * Ek = 1 := PowerSeries.inv_mul_cancel _ (by rw [hcE k (by omega)]; simp)
  have hQQ : QQ⁻¹ * QQ = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [QQ, map_mul, hcQ])
  have hD : IsUnit (F D) := by
    apply IsUnit.map
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [D, QQ, Ea, Ek, map_mul, hcQ, hcE a (by omega), hcE k (by omega)]
  -- Both sides times `D` reduce to `(q;q)_n` below degree `n + 1`.
  have hG : G * qPochFin X (k - l) * qPochFin X (l - 1) = qPochFin X (k - 1) := by
    have h := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) (k - l + (l - 1)) (k - l)
      (by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact h.trans (congrArg (qPochFin X) (by omega))
  have hkE : qPochFin X (k - 1) * Ek = qPochFin X (k - 1 + (n + 1)) := by
    rw [← qPochFin_add (k - 1) (n + 1)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show k - 1 + 1 + i = k + i by omega]
  have hmM : qPochFin X (m - 1) * Mp = qPochFin X (m - 1 + (l - 1)) := by
    rw [← qPochFin_add (m - 1) (l - 1)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show m - 1 + 1 + i = m + i by omega]
  have hmE : qPochFin X (m - 1 + (l - 1)) * Ea = qPochFin X (m - 1 + (l - 1) + (n + 1)) := by
    rw [← qPochFin_add (m - 1 + (l - 1)) (n + 1)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show m - 1 + (l - 1) + 1 + i = m + l - 1 + i by omega]
  have hsmall : F (qPochFin X (m - 1) * geomGF n (m - 1) 1) = 1 := by
    have h := hgeom (m - 1) 1 le_rfl
    rwa [show (∏ i ∈ Finset.range (m - 1), (1 - (X : ℚ⟦X⟧) ^ (1 + i))) = qPochFin X (m - 1) by
      rw [qPochFin]
      apply Finset.prod_congr rfl
      intro i _
      rw [Nat.add_comm]] at h
  have hlhs : F (geomGF n (n + 1) a * G * geomGF n (m - 1) 1 * D) = F (qPochFin X n) := by
    have e : geomGF n (n + 1) a * G * geomGF n (m - 1) 1 * D =
        (Ea * geomGF n (n + 1) a) * (qPochFin X (m - 1) * geomGF n (m - 1) 1) *
          ((G * qPochFin X (k - l) * qPochFin X (l - 1)) * Ek) := by
      simp only [D, QQ]
      ring
    rw [e, map_mul, map_mul, hgeom (n + 1) a (by omega), hsmall, hG, hkE,
      hstable _ (by omega), one_mul, one_mul]
  have hrhs : F (Ek⁻¹ * (Mp * QQ⁻¹) * D) = F (qPochFin X n) := by
    have e : Ek⁻¹ * (Mp * QQ⁻¹) * D =
        (Ek⁻¹ * Ek) * (QQ⁻¹ * QQ) * ((qPochFin X (m - 1) * Mp) * Ea) := by
      simp only [D]
      ring
    rw [e, hEk, hQQ, hmM, hmE, one_mul, one_mul, hstable _ (by omega)]
  have hcancel : F (geomGF n (n + 1) a * G * geomGF n (m - 1) 1) = F (Ek⁻¹ * (Mp * QQ⁻¹)) := by
    apply hD.mul_left_injective
    simp only [← map_mul]
    rw [hlhs, hrhs]
  have e1 : X ^ (k * m - (l - 1) * (m - 1)) * geomGF n (n + 1) (m + l - 1) *
      gaussBinom X (k - l + (l - 1)) (k - l) * geomGF n (m - 1) 1 =
      X ^ (k * m - (l - 1) * (m - 1)) * (geomGF n (n + 1) a * G * geomGF n (m - 1) 1) := by
    simp only [G, a]
    ring
  have e2 : (∏ i ∈ Finset.range (n + 1), (1 - (X : ℚ⟦X⟧) ^ (k + i)))⁻¹ *
      (X ^ (k * m - (l - 1) * (m - 1)) * (∏ i ∈ Finset.range (l - 1), (1 - X ^ (m + i))) *
        (qPochFin X (l - 1) * qPochFin X (k - l))⁻¹) =
      X ^ (k * m - (l - 1) * (m - 1)) * (Ek⁻¹ * (Mp * QQ⁻¹)) := by
    simp only [Ek, Mp, QQ]
    ring
  rw [e1, e2, map_mul F (X ^ _) (geomGF n (n + 1) a * G * geomGF n (m - 1) 1),
    map_mul F (X ^ _) (Ek⁻¹ * (Mp * QQ⁻¹)), hcancel]

end columnHook_size_genFun

open PowerSeries MathlibExt columnHook_size_genFun

/-- **Generating function for column-$m$ hooks of size $k$.** Let $n$, $m \ge 1$ and $k \ge 1$
be natural numbers. For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part
($0$ if it has fewer than $r$ parts), $\lambda'_m$ for the number of its parts that are at least
$m$, and $h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square
$(r, m)$. Let $H$ be the number of pairs $(\lambda, r)$ of a partition $\lambda$ of $n$ and a row
$1 \le r \le n$ with $m \le \lambda_r$ and $h_{r,m}(\lambda) = k$. In $\mathbb{Q}[[q]]$ write
$(a;q)_j = \prod_{i=0}^{j-1} (1 - a q^i)$ for $j \in \mathbb{N}$ and
$(a;q)_\infty = \prod_{i \ge 0} (1 - a q^i)$, so that $(q;q)_j = \prod_{i=1}^{j} (1 - q^i)$ and
$(q^m;q)_j = \prod_{i=0}^{j-1} (1 - q^{m+i})$, and let $P = \prod_{i=0}^{n} (1 - q^{k+i})^{-1}$.
Then $H$ is the coefficient of $q^n$ in
$$
P \sum_{l=1}^{k} \frac{q^{km - (l-1)(m-1)} (q^m;q)_{l-1}}{(q;q)_{l-1} (q;q)_{k-l}},
$$
and $H$ is also the coefficient of $q^n$ in
$$
q^{m+k-1} P \sum_{l=1}^{k} \frac{q^{(m-1)(k-l)} (q^m;q)_{l-1}}{(q;q)_{l-1} (q;q)_{k-l}}.
$$

$P$ is $1/(q^k;q)_\infty$ truncated after $n + 1$ factors, which changes no coefficient below
$q^{n+1}$; the exponent $km - (l-1)(m-1)$ is at least $k + m - 1$.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 4 (`integers-2025-A28-thm-4`). -/
public theorem columnHook_size_genFun (n m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let P : ℚ⟦X⟧ := (∏ i ∈ Finset.range (n + 1), (1 - X ^ (k + i)))⁻¹
    let mPoch : ℕ → ℚ⟦X⟧ := fun j => ∏ i ∈ Finset.range j, (1 - X ^ (m + i))
    ((∑ p : n.Partition, ((Finset.Icc 1 n).filter (fun s =>
        m ≤ partitionRowLen p s ∧ partitionHookLength p s m = k)).card : ℕ) : ℚ) =
      coeff n (P * ∑ l ∈ Finset.Icc 1 k, X ^ (k * m - (l - 1) * (m - 1)) * mPoch (l - 1) *
        (qPochFin X (l - 1) * qPochFin X (k - l))⁻¹) ∧
    ((∑ p : n.Partition, ((Finset.Icc 1 n).filter (fun s =>
        m ≤ partitionRowLen p s ∧ partitionHookLength p s m = k)).card : ℕ) : ℚ) =
      coeff n (X ^ (m + k - 1) * P * ∑ l ∈ Finset.Icc 1 k, X ^ ((m - 1) * (k - l)) *
        mPoch (l - 1) * (qPochFin X (l - 1) * qPochFin X (k - l))⁻¹) := by
  intro P mPoch
  have hfirst : ((∑ p : n.Partition, ((Finset.Icc 1 n).filter (fun s =>
      m ≤ partitionRowLen p s ∧ partitionHookLength p s m = k)).card : ℕ) : ℚ) =
      coeff n (P * ∑ l ∈ Finset.Icc 1 k, X ^ (k * m - (l - 1) * (m - 1)) * mPoch (l - 1) *
        (qPochFin X (l - 1) * qPochFin X (k - l))⁻¹) := by
    rw [count_eq_sum_slices n m k hm, Nat.cast_sum, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    rw [count_slice n m k l hm hl1, weighted_shapes]
    exact coeff_slice n m k l hm hl1 hlk
  refine ⟨hfirst, hfirst.trans ?_⟩
  congr 1
  rw [mul_comm (X ^ (m + k - 1)) P, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
  have hexp : k * m - (l - 1) * (m - 1) = m + k - 1 + (m - 1) * (k - l) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl1
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hlk
    simp only [Nat.add_sub_cancel_left]
    have h : (1 + l' + t) * (1 + m') = (1 + m' + (1 + l' + t) - 1 + m' * t) + l' * m' := by
      rw [show 1 + m' + (1 + l' + t) - 1 = 1 + m' + l' + t by omega]
      ring
    omega
  rw [hexp, pow_add]
  ring

end MetaMathlibExt

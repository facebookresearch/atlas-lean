/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
public import MathlibExt.Combinatorics.NoncrossingPartition.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases


/-!
# Indecomposable noncrossing nonnesting partitions and pattern avoidance

This module defines partition arcs and indecomposability for finite partitions and
permutations, and proves that, for `1 ≤ n`, the indecomposable noncrossing nonnesting
set partitions of `[n]` are in bijection with the indecomposable permutations of
`[n]` that avoid `321` and `3412` (Proposition 9). For at least two vertices, every
indecomposable noncrossing nonnesting partition has one block containing both
endpoints and otherwise singleton blocks. That block defines the increasing path;
the remaining vertices together with both endpoints define the decreasing path.
The one-point case is handled separately.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 9.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

/-- An arc of a set partition of `[n]`: `i < j` lie in one
block with no element of that block strictly between them.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 4.1 (arc
diagrams). -/
def IsPartitionArc {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i j : Fin n) : Prop :=
  i < j ∧ ∃ b ∈ P.parts, i ∈ b ∧ j ∈ b ∧ ∀ m ∈ b, ¬ (i < m ∧ m < j)

/-- A set partition of `[n]` is noncrossing and nonnesting:
it is noncrossing in the sense of the canonical
`NoncrossingPartition.IsNoncrossing`, and no two arcs
`(i₁, j₁)`, `(i₂, j₂)` nest, `i₁ < i₂ < j₂ < j₁`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 4.1. -/
def IsNoncrossingNonnesting {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  NoncrossingPartition.IsNoncrossing P ∧
    ∀ i₁ j₁ i₂ j₂ : Fin n, IsPartitionArc P i₁ j₁ → IsPartitionArc P i₂ j₂ →
      ¬ (i₁ < i₂ ∧ i₂ < j₂ ∧ j₂ < j₁)

/-- A set partition of `[n]` is indecomposable: no set of
its blocks partitions `[k]` for `1 ≤ k < n`, i.e. for every
such `k` some block meets both `[k]` and its complement.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 4.1. -/
def IsIndecomposablePartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < n →
    ¬ ∀ b ∈ P.parts, (∀ x ∈ b, x.val < k) ∨ (∀ x ∈ b, k ≤ x.val)

/-- A permutation of `[n]` is indecomposable: it is not a
direct sum of two nonempty permutations, i.e. it maps no
initial segment `[k]`, `1 ≤ k < n`, to itself.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 4.1, footnote 2. -/
def IsIndecomposablePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < n → ¬ ∀ x : Fin n, x.val < k → (σ x).val < k

private theorem arc_cut_exists {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hi : IsIndecomposablePartition P) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ a b : Fin n, IsPartitionArc P a b ∧ a.val < k ∧ k ≤ b.val := by
  classical
  have h := hi k hk hkn
  simp only [not_forall, not_or, not_le, not_lt, exists_prop] at h
  obtain ⟨s, hs, ⟨x, hx, hxk⟩, y, hy, hyk⟩ := h
  let left := s.filter (fun z => z.val < k)
  let right := s.filter (fun z => k ≤ z.val)
  have hl : left.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hyk⟩⟩
  have hr : right.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxk⟩⟩
  let a := left.max' hl
  let b := right.min' hr
  have ha : a ∈ s ∧ a.val < k := Finset.mem_filter.mp (left.max'_mem hl)
  have hb : b ∈ s ∧ k ≤ b.val := Finset.mem_filter.mp (right.min'_mem hr)
  refine ⟨a, b, ⟨by omega, s, hs, ha.1, hb.1, ?_⟩, ha.2, hb.2⟩
  intro m hm ham
  by_cases hmk : m.val < k
  · have hma : m ≤ a := left.le_max' m (Finset.mem_filter.mpr ⟨hm, hmk⟩)
    exact (not_lt_of_ge hma) ham.1
  · have hbm : b ≤ m := right.min'_le m (Finset.mem_filter.mpr ⟨hm, by omega⟩)
    exact (not_lt_of_ge hbm) ham.2

private theorem arc_no_overlap_left {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hnc : IsNoncrossingNonnesting P)
    (a b c d : Fin n) (hab : IsPartitionArc P a b) (hcd : IsPartitionArc P c d)
    (hac : a < c) (hcb : c < b) : False := by
  obtain ⟨hab', s, hs, has, hbs, hgap⟩ := hab
  obtain ⟨hcd', t, ht, hct, hdt, hgap'⟩ := hcd
  have hne : s ≠ t := by
    intro h
    exact hgap c (h ▸ hct) ⟨hac, hcb⟩
  have ha : P.part a = s := P.part_eq_of_mem hs has
  have hb : P.part b = s := P.part_eq_of_mem hs hbs
  have hc : P.part c = t := P.part_eq_of_mem ht hct
  have hd : P.part d = t := P.part_eq_of_mem ht hdt
  rcases lt_trichotomy b d with hbd | hbd | hdb
  · apply hnc.1
    refine ⟨a, c, b, d, hac, hcb, hbd, ha.trans hb.symm, hc.trans hd.symm, ?_⟩
    intro h
    exact hne (ha.symm.trans (h.trans hc))
  · exact hne (P.eq_of_mem_parts hs ht hbs (hbd ▸ hdt))
  · exact hnc.2 a b c d ⟨hab', s, hs, has, hbs, hgap⟩
      ⟨hcd', t, ht, hct, hdt, hgap'⟩ ⟨hac, hcd', hdb⟩

private theorem arc_cut_unique {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hnc : IsNoncrossingNonnesting P)
    (k : ℕ) (a b c d : Fin n) (hab : IsPartitionArc P a b)
    (hcd : IsPartitionArc P c d) (ha : a.val < k) (hb : k ≤ b.val)
    (hc : c.val < k) (hd : k ≤ d.val) : a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact (arc_no_overlap_left P hnc a b c d hab hcd h (by omega)).elim
    · exact h
    · exact (arc_no_overlap_left P hnc c d a b hcd hab h (by omega)).elim
  subst c
  obtain ⟨_, s, hs, has, hbs, hgap⟩ := hab
  obtain ⟨_, t, ht, hat, hdt, hgap'⟩ := hcd
  have hst : s = t := P.eq_of_mem_parts hs ht has hat
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy b d with h | h | h
  · exact (hgap' b (hst ▸ hbs) ⟨by omega, h⟩).elim
  · exact h
  · exact (hgap d (hst.symm ▸ hdt) ⟨by omega, h⟩).elim

private theorem arc_block_zero {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hnc : IsNoncrossingNonnesting P)
    (hi : IsIndecomposablePartition P) (z : Fin n) (hz : z.val = 0)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n)
    (hab : IsPartitionArc P a b) (ha : a.val < k) (hb : k ≤ b.val) :
    P.part a = P.part z := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · have haz : a = z := Fin.ext (by omega)
      rw [haz]
    · have hk' : 1 ≤ k := by omega
      obtain ⟨c, d, hcd, hc, hd⟩ := arc_cut_exists P hi k hk' (by omega)
      have hcz := ih hk' (by omega) c d hcd hc hd
      by_cases hd' : k + 1 ≤ d.val
      · have heq := arc_cut_unique P hnc (k + 1) a b c d hab hcd ha hb (by omega) hd'
        rw [heq.1, hcz]
      · have hdk : d.val = k := by omega
        have hak : a.val = k := by
          by_contra h
          have heq := arc_cut_unique P hnc k a b c d hab hcd (by omega) (by omega) hc hd
          have hbd := congrArg Fin.val heq.2
          omega
        have had : a = d := Fin.ext (hak.trans hdk.symm)
        obtain ⟨_, s, hs, hcs, hds, _⟩ := hcd
        rw [had, P.part_eq_of_mem hs hds, ← P.part_eq_of_mem hs hcs, hcz]

private theorem arc_from_block {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (s : Finset (Fin n))
    (hs : s ∈ P.parts) (x y : Fin n) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
    ∃ b, IsPartitionArc P x b := by
  let t := s.filter (fun z => x < z)
  have ht : t.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
  let b := t.min' ht
  have hb : b ∈ s ∧ x < b := Finset.mem_filter.mp (t.min'_mem ht)
  refine ⟨b, hb.2, s, hs, hx, hb.1, ?_⟩
  intro m hm hxm
  have hbm := t.min'_le m (Finset.mem_filter.mpr ⟨hm, hxm.1⟩)
  exact (not_lt_of_ge hbm) hxm.2

private theorem partition_other_blocks_singleton {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hnc : IsNoncrossingNonnesting P)
    (hi : IsIndecomposablePartition P) (z : Fin n) (hz : z.val = 0)
    (s : Finset (Fin n)) (hs : s ∈ P.parts) (hne : s ≠ P.part z) : s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have ordered (x y : Fin n) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) : False := by
    obtain ⟨b, hxb⟩ := arc_from_block P s hs x y hx hy hxy
    have hblock := arc_block_zero P hnc hi z hz (x.val + 1) (by omega)
      (by have := b.isLt; have := hxb.1; omega) x b hxb (by omega) (by have := hxb.1; omega)
    exact hne ((P.part_eq_of_mem hs hx).symm.trans hblock)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ordered x y hx hy h
  · exact ordered y x hy hx h

private theorem partition_endpoints {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 2))))
    (hnc : IsNoncrossingNonnesting P) (hi : IsIndecomposablePartition P) :
    P.part (0 : Fin (n + 2)) = P.part (Fin.last (n + 1)) := by
  obtain ⟨a, b, hab, ha, hb⟩ := arc_cut_exists P hi (n + 1) (by omega) (by omega)
  have hblock := arc_block_zero P hnc hi 0 rfl (n + 1) (by omega) (by omega) a b hab ha hb
  have hblast : b = Fin.last (n + 1) := Fin.ext (by have := b.isLt; simp; omega)
  obtain ⟨_, s, hs, has, hbs, _⟩ := hab
  rw [← hblock, ← hblast, P.part_eq_of_mem hs has, P.part_eq_of_mem hs hbs]

private theorem partition_normal_form {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 2)))) :
    IsNoncrossingNonnesting P ∧ IsIndecomposablePartition P ↔
      P.part (0 : Fin (n + 2)) = P.part (Fin.last (n + 1)) ∧
      ∀ s ∈ P.parts, s ≠ P.part 0 → s.card ≤ 1 := by
  constructor
  · rintro ⟨hnc, hi⟩
    exact ⟨partition_endpoints P hnc hi,
      fun s hs hne => partition_other_blocks_singleton P hnc hi 0 rfl s hs hne⟩
  · rintro ⟨hend, hsingle⟩
    have block_eq (s : Finset (Fin (n + 2))) (hs : s ∈ P.parts)
        (x y : Fin (n + 2)) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : s = P.part 0 := by
      by_contra h
      exact hxy (Finset.card_le_one.mp (hsingle s hs h) x hx y hy)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
      have ha := NoncrossingPartition.mem_part_self P a
      have hc : c ∈ P.part a := hac ▸ NoncrossingPartition.mem_part_self P c
      have hb := NoncrossingPartition.mem_part_self P b
      have hd : d ∈ P.part b := hbd ▸ NoncrossingPartition.mem_part_self P d
      have hs := block_eq (P.part a) (NoncrossingPartition.part_mem_parts P a) a c ha hc
        (ne_of_lt (hab.trans hbc))
      have ht := block_eq (P.part b) (NoncrossingPartition.part_mem_parts P b) b d hb hd
        (ne_of_lt (hbc.trans hcd))
      exact hne (hs.trans ht.symm)
    · intro a b c d hab hcd hnested
      obtain ⟨hab', s, hs, has, hbs, hgap⟩ := hab
      obtain ⟨hcd', t, ht, hct, hdt, _⟩ := hcd
      have hs' := block_eq s hs a b has hbs hab'.ne
      have ht' := block_eq t ht c d hct hdt hcd'.ne
      exact hgap c ((hs'.trans ht'.symm) ▸ hct)
        ⟨hnested.1, hnested.2.1.trans hnested.2.2⟩
    · intro k hk hkn hsplit
      have hlast : Fin.last (n + 1) ∈ P.part 0 :=
        hend ▸ NoncrossingPartition.mem_part_self P (Fin.last (n + 1))
      rcases hsplit (P.part 0) (NoncrossingPartition.part_mem_parts P 0) with h | h
      · have hbound := h (Fin.last (n + 1)) hlast
        simp only [Fin.val_last] at hbound
        omega
      · have hbound := h 0 (NoncrossingPartition.mem_part_self P 0)
        simp only [Fin.val_zero] at hbound
        omega

private theorem has3412_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    HasPattern σ pat3412 ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ σ c < σ d ∧ σ d < σ a ∧ σ a < σ b := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e 0, e 1, e 2, e 3, he 0 1 (by decide), he 1 2 (by decide),
      he 2 3 (by decide), (h 2 3).2 (by decide), (h 3 0).2 (by decide),
      (h 0 1).2 (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> assumption)
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [pat3412] <;> omega

private theorem cut_card_balance {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun x => x.val < k ∧ k ≤ (σ x).val)).card =
    ((Finset.univ : Finset (Fin n)).filter
      (fun x => k ≤ x.val ∧ (σ x).val < k)).card := by
  let s := (Finset.univ : Finset (Fin n)).filter (fun x => x.val < k)
  let t := s.image σ.symm
  have ht (x : Fin n) : x ∈ t ↔ (σ x).val < k := by
    simp [t, s, Finset.mem_image, Equiv.symm_apply_eq]
  have hup : (Finset.univ.filter (fun x => x.val < k ∧ k ≤ (σ x).val)) = s \ t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, ht]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdown : (Finset.univ.filter (fun x => k ≤ x.val ∧ (σ x).val < k)) = t \ s := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, ht]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hup, hdown, Finset.card_sdiff_eq_card_sdiff_iff]
  exact (Finset.card_image_of_injective s σ.symm.injective).symm

private theorem cut_up_unique {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h321 : ¬ HasPattern σ pat321) (h3412 : ¬ HasPattern σ pat3412) (k : ℕ)
    (a b : Fin n) (ha : a.val < k ∧ k ≤ (σ a).val)
    (hb : b.val < k ∧ k ≤ (σ b).val) : a = b := by
  let up := (Finset.univ : Finset (Fin n)).filter (fun x => x.val < k ∧ k ≤ (σ x).val)
  let down := (Finset.univ : Finset (Fin n)).filter (fun x => k ≤ x.val ∧ (σ x).val < k)
  have hcard : up.card = down.card := cut_card_balance σ k
  by_contra hne
  have hlarge : 1 < up.card := Finset.one_lt_card.mpr
    ⟨a, by simpa [up] using ha, b, by simpa [up] using hb, hne⟩
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (hcard ▸ hlarge)
  have hc' : k ≤ c.val ∧ (σ c).val < k := by simpa [down] using hc
  have hd' : k ≤ d.val ∧ (σ d).val < k := by simpa [down] using hd
  have ordered (x y : Fin n) (hx : x.val < k ∧ k ≤ (σ x).val)
      (hy : y.val < k ∧ k ≤ (σ y).val) (hxy : x < y)
      (z w : Fin n) (hz : k ≤ z.val ∧ (σ z).val < k)
      (hw : k ≤ w.val ∧ (σ w).val < k) (hzw : z < w) : False := by
    have hyz : y < z := by omega
    have hxz : x < z := by omega
    have hwx : σ w < σ x := by omega
    have hzy : σ z < σ y := by omega
    have hxy' : σ x < σ y := by
      by_contra h
      have hyx : σ y < σ x := lt_of_le_of_ne (le_of_not_gt h) (σ.injective.ne hxy.ne.symm)
      exact h321 ((hasPattern_pat321_iff σ).mpr ⟨x, y, z, hxy, hyz, hzy, hyx⟩)
    have hzw' : σ z < σ w := by
      by_contra h
      have hwz : σ w < σ z := lt_of_le_of_ne (le_of_not_gt h) (σ.injective.ne hzw.ne.symm)
      have hzx : σ z < σ x := by omega
      exact h321 ((hasPattern_pat321_iff σ).mpr ⟨x, z, w, hxz, hzw, hwz, hzx⟩)
    exact h3412 ((has3412_iff σ).mpr ⟨x, y, z, w, hxy, hyz, hzw, hzw', hwx, hxy'⟩)
  rcases lt_or_gt_of_ne hne with hab | hba <;>
    rcases lt_or_gt_of_ne hcd with hcd' | hdc
  · exact ordered a b ha hb hab c d hc' hd' hcd'
  · exact ordered a b ha hb hab d c hd' hc' hdc
  · exact ordered b a hb ha hba c d hc' hd' hcd'
  · exact ordered b a hb ha hba d c hd' hc' hdc

private theorem cut_up_existsUnique {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h321 : ¬ HasPattern σ pat321) (h3412 : ¬ HasPattern σ pat3412)
    (hi : IsIndecomposablePerm σ) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃! x : Fin n, x.val < k ∧ k ≤ (σ x).val := by
  have hex : ∃ x : Fin n, x.val < k ∧ k ≤ (σ x).val := by
    by_contra h
    apply hi k hk hkn
    intro x hx
    by_contra hs
    exact h ⟨x, hx, Nat.le_of_not_gt hs⟩
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, hx, fun y hy => cut_up_unique σ h321 h3412 k y x hy hx⟩

private theorem cut_down_unique {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hu : ∀ k (a b : Fin n), a.val < k ∧ k ≤ (σ a).val →
      b.val < k ∧ k ≤ (σ b).val → a = b)
    (k : ℕ) (a b : Fin n) (ha : k ≤ a.val ∧ (σ a).val < k)
    (hb : k ≤ b.val ∧ (σ b).val < k) : a = b := by
  let up := (Finset.univ : Finset (Fin n)).filter (fun x => x.val < k ∧ k ≤ (σ x).val)
  let down := (Finset.univ : Finset (Fin n)).filter (fun x => k ≤ x.val ∧ (σ x).val < k)
  have hup : up.card ≤ 1 := Finset.card_le_one.mpr (by
    intro x hx y hy
    exact hu k x y (by simpa [up] using hx) (by simpa [up] using hy))
  have hdown : down.card ≤ 1 := (cut_card_balance σ k) ▸ hup
  exact Finset.card_le_one.mp hdown a (by simpa [down] using ha) b (by simpa [down] using hb)

private theorem cut_down_exists {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hex : ∃ x : Fin n, x.val < k ∧ k ≤ (σ x).val) :
    ∃ x : Fin n, k ≤ x.val ∧ (σ x).val < k := by
  let up := (Finset.univ : Finset (Fin n)).filter (fun x => x.val < k ∧ k ≤ (σ x).val)
  let down := (Finset.univ : Finset (Fin n)).filter (fun x => k ≤ x.val ∧ (σ x).val < k)
  obtain ⟨x, hx⟩ := hex
  have hup : 0 < up.card := Finset.card_pos.mpr ⟨x, by simpa [up] using hx⟩
  have hdown : 0 < down.card := (cut_card_balance σ k) ▸ hup
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hdown
  exact ⟨y, by simpa [down] using hy⟩

private theorem avoider_no_fixed {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (h321 : ¬ HasPattern σ pat321) (hi : IsIndecomposablePerm σ)
    (x : Fin (n + 2)) : σ x ≠ x := by
  intro hfix
  by_cases hx0 : x.val = 0
  · apply hi 1 (by omega) (by omega)
    intro y hy
    have hyx : y = x := Fin.ext (by omega)
    rw [hyx, hfix]
    omega
  · have hxpos : 1 ≤ x.val := by omega
    have hex : ∃ a : Fin (n + 2), a.val < x.val ∧ x.val ≤ (σ a).val := by
      by_contra h
      apply hi x.val hxpos x.isLt
      intro a ha
      by_contra hs
      exact h ⟨a, ha, by omega⟩
    obtain ⟨a, ha, hsa⟩ := hex
    obtain ⟨c, hc, hsc⟩ := cut_down_exists σ x.val ⟨a, ha, hsa⟩
    have hax : a ≠ x := by intro h; subst a; omega
    have hsax : σ a ≠ x := by rw [← hfix]; exact σ.injective.ne hax
    have hcx : c ≠ x := by intro h; subst c; rw [hfix] at hsc; omega
    have hax' : a < x := ha
    have hxc : x < c := lt_of_le_of_ne hc hcx.symm
    have hscx : σ c < σ x := by rw [hfix]; exact hsc
    have hxsa : σ x < σ a := by rw [hfix]; exact lt_of_le_of_ne hsa hsax.symm
    exact h321 ((hasPattern_pat321_iff σ).mpr ⟨a, x, c, hax', hxc, hscx, hxsa⟩)

private theorem avoids_of_cut_unique {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hu : ∀ k (a b : Fin n), a.val < k ∧ k ≤ (σ a).val →
      b.val < k ∧ k ≤ (σ b).val → a = b)
    (hf : ∀ x : Fin n, σ x ≠ x) : ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 := by
  have hd := cut_down_unique σ hu
  constructor
  · rintro h
    obtain ⟨a, b, c, hab, hbc, hcb, hba⟩ := (hasPattern_pat321_iff σ).mp h
    rcases lt_or_gt_of_ne (hf b) with h | h
    · have heq := hd b.val b c ⟨le_rfl, h⟩ ⟨by omega, by omega⟩
      exact hbc.ne heq
    · have heq := hu (b.val + 1) a b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      exact hab.ne heq
  · rintro h
    obtain ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩ := (has3412_iff σ).mp h
    by_cases h : b < σ a
    · have heq := hu (b.val + 1) a b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      exact hab.ne heq
    · have heq := hd (b.val + 1) c d ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      exact hcd.ne heq

private abbrev EndpointBlock (n : ℕ) :=
  {s : Finset (Fin (n + 2)) // (0 : Fin (n + 2)) ∈ s ∧ Fin.last (n + 1) ∈ s}

private def partner {n : ℕ} (s : EndpointBlock n) : Finset (Fin (n + 2)) :=
  Finset.univ.filter (fun x => x ∉ s.val ∨ x = 0 ∨ x = Fin.last (n + 1))

private def nextVertex {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2))
    (hx : x < Fin.last (n + 1)) : Fin (n + 2) :=
  (s.val.filter (fun y => x < y)).min' ⟨Fin.last (n + 1), Finset.mem_filter.mpr ⟨s.property.2, hx⟩⟩

private theorem nextVertex_spec {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2))
    (hx : x < Fin.last (n + 1)) :
    nextVertex s x hx ∈ s.val ∧ x < nextVertex s x hx ∧
      ∀ y ∈ s.val, x < y → nextVertex s x hx ≤ y := by
  have h := Finset.min'_mem (s.val.filter (fun y => x < y))
    ⟨Fin.last (n + 1), Finset.mem_filter.mpr ⟨s.property.2, hx⟩⟩
  have hm : nextVertex s x hx ∈ s.val ∧ x < nextVertex s x hx := Finset.mem_filter.mp h
  exact ⟨hm.1, hm.2, fun y hy hxy => Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hxy⟩)⟩

private def prevVertex {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2))
    (hx : (0 : Fin (n + 2)) < x) : Fin (n + 2) :=
  ((partner s).filter (fun y => y < x)).max'
    ⟨0, Finset.mem_filter.mpr ⟨by simp [partner], hx⟩⟩

private theorem prevVertex_spec {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2))
    (hx : (0 : Fin (n + 2)) < x) :
    prevVertex s x hx ∈ partner s ∧ prevVertex s x hx < x ∧
      ∀ y ∈ partner s, y < x → y ≤ prevVertex s x hx := by
  have h := Finset.max'_mem ((partner s).filter (fun y => y < x))
    ⟨0, Finset.mem_filter.mpr ⟨by simp [partner], hx⟩⟩
  have hm : prevVertex s x hx ∈ partner s ∧ prevVertex s x hx < x := Finset.mem_filter.mp h
  exact ⟨hm.1, hm.2, fun y hy hyx => Finset.le_max' _ y (Finset.mem_filter.mpr ⟨hy, hyx⟩)⟩

private theorem positive_of_not_up {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2))
    (hx : ¬ (x ∈ s.val ∧ x < Fin.last (n + 1))) : (0 : Fin (n + 2)) < x := by
  by_contra h
  have hx0 : x = 0 := Fin.ext (by change x.val = 0; change ¬ 0 < x.val at h; omega)
  subst x
  exact hx ⟨s.property.1, by change 0 < n + 1; omega⟩

private theorem partner_of_not_up {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2))
    (hx : ¬ (x ∈ s.val ∧ x < Fin.last (n + 1))) : x ∈ partner s := by
  simp only [partner, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hxs : x ∈ s.val
  · right; right
    apply Fin.ext
    have := x.isLt
    have h : ¬ x < Fin.last (n + 1) := fun h => hx ⟨hxs, h⟩
    simp only [Fin.lt_def, Fin.val_last] at h
    change x.val = n + 1
    omega
  · exact Or.inl hxs

private def pathFn {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2)) : Fin (n + 2) :=
  if hx : x ∈ s.val ∧ x < Fin.last (n + 1) then nextVertex s x hx.2
  else prevVertex s x (positive_of_not_up s x hx)

private theorem pathFn_injective {n : ℕ} (s : EndpointBlock n) : Function.Injective (pathFn s) := by
  intro x y hxy
  unfold pathFn at hxy
  split_ifs at hxy with hx hy hy
  · have hnx := nextVertex_spec s x hx.2
    have hny := nextVertex_spec s y hy.2
    rcases lt_trichotomy x y with h | h | h
    · have hle := hnx.2.2 y hy.1 h
      rw [hxy] at hle
      exact (not_lt_of_ge hle hny.2.1).elim
    · exact h
    · have hle := hny.2.2 x hx.1 h
      rw [← hxy] at hle
      exact (not_lt_of_ge hle hnx.2.1).elim
  · have hn := nextVertex_spec s x hx.2
    have hp := prevVertex_spec s y (positive_of_not_up s y hy)
    have hm := hp.1
    rw [← hxy] at hm
    simp only [partner, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with h | h | h
    · exact (h hn.1).elim
    · have hlt := hn.2.1; rw [h] at hlt; change _ < (0 : ℕ) at hlt; omega
    · have hlt := hp.2.1; rw [← hxy, h] at hlt; change n + 1 < y.val at hlt; have := y.isLt; omega
  · have hn := nextVertex_spec s y hy.2
    have hp := prevVertex_spec s x (positive_of_not_up s x hx)
    have hm := hp.1
    rw [hxy] at hm
    simp only [partner, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with h | h | h
    · exact (h hn.1).elim
    · have hlt := hn.2.1; rw [h] at hlt; change _ < (0 : ℕ) at hlt; omega
    · have hlt := hp.2.1; rw [hxy, h] at hlt; change n + 1 < x.val at hlt; have := x.isLt; omega
  · have hpx := prevVertex_spec s x (positive_of_not_up s x hx)
    have hpy := prevVertex_spec s y (positive_of_not_up s y hy)
    rcases lt_trichotomy x y with h | h | h
    · have hle := hpy.2.2 x (partner_of_not_up s x hx) h
      rw [← hxy] at hle
      exact (not_lt_of_ge hle hpx.2.1).elim
    · exact h
    · have hle := hpx.2.2 y (partner_of_not_up s y hy) h
      rw [hxy] at hle
      exact (not_lt_of_ge hle hpy.2.1).elim

private noncomputable def pathPerm {n : ℕ} (s : EndpointBlock n) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.ofBijective (pathFn s) (pathFn_injective s).bijective_of_finite

private theorem pathPerm_no_fixed {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2)) :
    pathPerm s x ≠ x := by
  change pathFn s x ≠ x
  unfold pathFn
  split_ifs with hx
  · exact (nextVertex_spec s x hx.2).2.1.ne.symm
  · exact (prevVertex_spec s x (positive_of_not_up s x hx)).2.1.ne

private theorem pathPerm_cut_unique {n : ℕ} (s : EndpointBlock n) (k : ℕ)
    (a b : Fin (n + 2)) (ha : a.val < k ∧ k ≤ (pathPerm s a).val)
    (hb : b.val < k ∧ k ≤ (pathPerm s b).val) : a = b := by
  change a.val < k ∧ k ≤ (pathFn s a).val at ha
  change b.val < k ∧ k ≤ (pathFn s b).val at hb
  unfold pathFn at ha hb
  split_ifs at ha with ha'
  · split_ifs at hb with hb'
    · have hna := nextVertex_spec s a ha'.2
      have hnb := nextVertex_spec s b hb'.2
      rcases lt_trichotomy a b with h | h | h
      · have := hna.2.2 b hb'.1 h; omega
      · exact h
      · have := hnb.2.2 a ha'.1 h; omega
    · have := (prevVertex_spec s b (positive_of_not_up s b hb')).2.1; omega
  · have := (prevVertex_spec s a (positive_of_not_up s a ha')).2.1; omega

private theorem pathPerm_indecomposable {n : ℕ} (s : EndpointBlock n) :
    IsIndecomposablePerm (pathPerm s) := by
  intro k hk hkn hclosed
  let t := s.val.filter (fun x => x.val < k)
  have ht : t.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨s.property.1, by change 0 < k; omega⟩⟩
  let x := t.max' ht
  have hx : x ∈ s.val ∧ x.val < k := Finset.mem_filter.mp (t.max'_mem ht)
  have hxl : x < Fin.last (n + 1) := by change x.val < n + 1; omega
  have hmap : pathPerm s x = nextVertex s x hxl := by
    change pathFn s x = _
    unfold pathFn
    rw [dite_eq_left (show x ∈ s.val ∧ x < Fin.last (n + 1) from ⟨hx.1, hxl⟩)]
  have hnext := nextVertex_spec s x hxl
  have hbound := hclosed x hx.2
  rw [hmap] at hbound
  have hle := t.le_max' (nextVertex s x hxl) (Finset.mem_filter.mpr ⟨hnext.1, hbound⟩)
  exact (not_lt_of_ge hle) hnext.2.1

private def permBlock {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hf : ∀ x, σ x ≠ x) : EndpointBlock n :=
  ⟨Finset.univ.filter (fun x => x < σ x ∨ x = Fin.last (n + 1)), by
    constructor
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      left
      have h := hf 0
      have hv : (σ 0).val ≠ 0 := fun heq => h (Fin.ext heq)
      change 0 < (σ 0).val
      omega
    · simp⟩

private theorem mem_permBlock {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) (hf : ∀ x, σ x ≠ x)
    (x : Fin (n + 2)) : x ∈ (permBlock σ hf).val ↔ x < σ x ∨ x = Fin.last (n + 1) := by
  simp [permBlock]

private theorem permBlock_up {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) (hf : ∀ x, σ x ≠ x)
    (x : Fin (n + 2)) :
    x ∈ (permBlock σ hf).val ∧ x < Fin.last (n + 1) ↔ x < σ x := by
  rw [mem_permBlock]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · rw [h] at hx; exact (lt_irrefl _ hx).elim
  · intro h
    exact ⟨Or.inl h, by change x.val < n + 1; have := (σ x).isLt; omega⟩

private theorem perm_eq_pathPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (h321 : ¬ HasPattern σ pat321) (h3412 : ¬ HasPattern σ pat3412)
    (hi : IsIndecomposablePerm σ) :
    σ = pathPerm (permBlock σ (avoider_no_fixed σ h321 hi)) := by
  let hf := avoider_no_fixed σ h321 hi
  let s := permBlock σ hf
  have hu := cut_up_unique σ h321 h3412
  have hd := cut_down_unique σ hu
  have hex (k : ℕ) (hk : 1 ≤ k) (hkn : k < n + 2) :
      ∃ x : Fin (n + 2), x.val < k ∧ k ≤ (σ x).val :=
    (cut_up_existsUnique σ h321 h3412 hi k hk hkn).exists
  have hdown (k : ℕ) (hk : 1 ≤ k) (hkn : k < n + 2) :
      ∃ x : Fin (n + 2), k ≤ x.val ∧ (σ x).val < k := cut_down_exists σ k (hex k hk hkn)
  apply Equiv.ext
  intro x
  change σ x = pathFn s x
  unfold pathFn
  split_ifs with hx
  · have hxup : x < σ x := (permBlock_up σ hf x).mp hx
    have hdest : σ x ∈ s.val := by
      rw [mem_permBlock]
      by_cases hlast : σ x = Fin.last (n + 1)
      · exact Or.inr hlast
      · have hbound : (σ x).val < n + 1 := by
          have := (σ x).isLt
          have hne : (σ x).val ≠ n + 1 := fun h => hlast (Fin.ext h)
          omega
        obtain ⟨a, ha, hsa⟩ := hex ((σ x).val + 1) (by omega) (by omega)
        have hae : a = σ x := by
          by_contra h
          have hlt : a.val < (σ x).val := by
            have hne : a.val ≠ (σ x).val := fun heq => h (Fin.ext heq)
            omega
          have heq := hu (σ x).val a x ⟨hlt, by omega⟩ ⟨hxup, le_rfl⟩
          subst a
          omega
        left
        rw [← hae]
        omega
    have hnext := nextVertex_spec s x hx.2
    have hle := hnext.2.2 (σ x) hdest hxup
    apply le_antisymm ?_ hle
    by_contra h
    have hlt : nextVertex s x hx.2 < σ x := lt_of_not_ge h
    have hmid : nextVertex s x hx.2 < σ (nextVertex s x hx.2) := by
      apply (permBlock_up σ hf _).mp
      exact ⟨hnext.1, by change (nextVertex s x hx.2).val < n + 1; have := (σ x).isLt; omega⟩
    have heq := hu ((nextVertex s x hx.2).val + 1) x (nextVertex s x hx.2)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    exact hnext.2.1.ne heq
  · have hxdown : σ x < x := by
      have hnot : ¬ x < σ x := fun h => hx ((permBlock_up σ hf x).mpr h)
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hf x)
    have hdest : σ x ∈ partner s := by
      simp only [partner, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hzero : σ x = 0
      · exact Or.inr (Or.inl hzero)
      · have hpos : 1 ≤ (σ x).val := by
          have hne : (σ x).val ≠ 0 := fun h => hzero (Fin.ext h)
          omega
        obtain ⟨a, ha, hsa⟩ := hdown (σ x).val hpos (σ x).isLt
        have hae : a = σ x := by
          by_contra h
          have hlt : (σ x).val < a.val := by
            have hne : a.val ≠ (σ x).val := fun heq => h (Fin.ext heq)
            omega
          have heq := hd ((σ x).val + 1) a x ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          subst a
          omega
        have hdes : σ (σ x) < σ x := by simpa only [Fin.lt_def, hae] using hsa
        left
        rw [mem_permBlock]
        rintro (h | h)
        · exact (not_lt_of_ge hdes.le) h
        · have := hxdown; rw [h] at this; change n + 1 < x.val at this; have := x.isLt; omega
    have hprev := prevVertex_spec s x (positive_of_not_up s x hx)
    have hle := hprev.2.2 (σ x) hdest hxdown
    apply le_antisymm hle ?_
    by_contra h
    have hlt : σ x < prevVertex s x (positive_of_not_up s x hx) := lt_of_not_ge h
    let y := prevVertex s x (positive_of_not_up s x hx)
    change σ x < y at hlt
    have hy : σ y < y := by
      have hmem := hprev.1
      simp only [partner, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hnot : ¬ y < σ y := by
        intro h
        rcases hmem with hm | hm | hm
        · exact hm ((mem_permBlock σ hf y).mpr (Or.inl h))
        · change y = 0 at hm; rw [hm] at hlt; change (σ x).val < 0 at hlt; omega
        · change y = Fin.last (n + 1) at hm
          have hyx : y < x := hprev.2.1
          rw [hm] at hyx
          change n + 1 < x.val at hyx
          have := x.isLt
          omega
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hf y)
    have heq := hd y.val x y ⟨by have := hprev.2.1; omega, hlt⟩ ⟨le_rfl, hy⟩
    exact hprev.2.1.ne heq.symm

private theorem permBlock_pathPerm {n : ℕ} (s : EndpointBlock n)
    (hf : ∀ x, pathPerm s x ≠ x) : permBlock (pathPerm s) hf = s := by
  apply Subtype.ext
  ext x
  rw [mem_permBlock]
  change (x < pathFn s x ∨ x = Fin.last (n + 1)) ↔ x ∈ s.val
  unfold pathFn
  split_ifs with hx
  · constructor
    · intro _; exact hx.1
    · intro _; exact Or.inl (nextVertex_spec s x hx.2).2.1
  · constructor
    · rintro (h | h)
      · exact (not_lt_of_ge (prevVertex_spec s x (positive_of_not_up s x hx)).2.1.le h).elim
      · exact h ▸ s.property.2
    · intro hxs
      right
      have hnot : ¬ x < Fin.last (n + 1) := fun h => hx ⟨hxs, h⟩
      apply Fin.ext
      change x.val = n + 1
      change ¬ x.val < n + 1 at hnot
      have := x.isLt
      omega

private def blockSetoid {n : ℕ} (s : EndpointBlock n) : Setoid (Fin (n + 2)) where
  r x y := x = y ∨ x ∈ s.val ∧ y ∈ s.val
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm), by
      intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inr ⟨hxy.1, hyz.2⟩⟩

private instance blockSetoid_decidable {n : ℕ} (s : EndpointBlock n) :
    DecidableRel (blockSetoid s).r := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ x ∈ s.val ∧ y ∈ s.val))

private def blockPartition {n : ℕ} (s : EndpointBlock n) :
    Finpartition (Finset.univ : Finset (Fin (n + 2))) := Finpartition.ofSetoid (blockSetoid s)

private theorem blockPartition_mem {n : ℕ} (s : EndpointBlock n) (x y : Fin (n + 2)) :
    y ∈ (blockPartition s).part x ↔ x = y ∨ x ∈ s.val ∧ y ∈ s.val :=
  Finpartition.mem_part_ofSetoid_iff_rel

private theorem blockPartition_part_mem {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2))
    (hx : x ∈ s.val) : (blockPartition s).part x = s.val := by
  ext y
  rw [blockPartition_mem]
  constructor
  · rintro (h | h)
    · exact h ▸ hx
    · exact h.2
  · intro hy; exact Or.inr ⟨hx, hy⟩

private theorem blockPartition_part_notMem {n : ℕ} (s : EndpointBlock n) (x : Fin (n + 2))
    (hx : x ∉ s.val) : (blockPartition s).part x = {x} := by
  ext y
  rw [blockPartition_mem]
  simp [hx, eq_comm]

private theorem blockPartition_good {n : ℕ} (s : EndpointBlock n) :
    IsNoncrossingNonnesting (blockPartition s) ∧ IsIndecomposablePartition (blockPartition s) := by
  apply (partition_normal_form _).mpr
  have hzero := blockPartition_part_mem s 0 s.property.1
  have hlast := blockPartition_part_mem s (Fin.last (n + 1)) s.property.2
  refine ⟨hzero.trans hlast.symm, ?_⟩
  intro t ht hne
  obtain ⟨x, hx⟩ := (blockPartition s).nonempty_of_mem_parts ht
  have hpart := (blockPartition s).part_eq_of_mem ht hx
  by_cases hxs : x ∈ s.val
  · exact (hne (hpart.symm.trans ((blockPartition_part_mem s x hxs).trans hzero.symm))).elim
  · rw [← hpart, blockPartition_part_notMem s x hxs]
    simp

private def partitionBlock {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 2))))
    (hnc : IsNoncrossingNonnesting P) (hi : IsIndecomposablePartition P) : EndpointBlock n :=
  ⟨P.part 0, NoncrossingPartition.mem_part_self P 0,
    partition_endpoints P hnc hi ▸ NoncrossingPartition.mem_part_self P (Fin.last (n + 1))⟩

private theorem blockPartition_partitionBlock {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 2))))
    (hnc : IsNoncrossingNonnesting P) (hi : IsIndecomposablePartition P) :
    blockPartition (partitionBlock P hnc hi) = P := by
  let s := partitionBlock P hnc hi
  have hsame (x : Fin (n + 2)) : (blockPartition s).part x = P.part x := by
    by_cases hx : x ∈ s.val
    · rw [blockPartition_part_mem s x hx]
      exact (P.part_eq_of_mem (NoncrossingPartition.part_mem_parts P 0) hx).symm
    · have hne : P.part x ≠ P.part 0 := by
        intro h
        apply hx
        change x ∈ P.part 0
        rw [← h]
        exact NoncrossingPartition.mem_part_self P x
      have hcard := partition_other_blocks_singleton P hnc hi 0 rfl (P.part x)
        (NoncrossingPartition.part_mem_parts P x) hne
      rw [blockPartition_part_notMem s x hx]
      ext y
      constructor
      · intro h
        have hyx := Finset.mem_singleton.mp h
        rw [hyx]
        exact NoncrossingPartition.mem_part_self P x
      · intro hy
        exact Finset.mem_singleton.mpr
          (Finset.card_le_one.mp hcard y hy x (NoncrossingPartition.mem_part_self P x))
  apply Finpartition.ext
  ext t
  constructor
  · intro ht
    obtain ⟨x, hx⟩ := (blockPartition s).nonempty_of_mem_parts ht
    have heq := (blockPartition s).part_eq_of_mem ht hx
    have hm := NoncrossingPartition.part_mem_parts P x
    rwa [← hsame x, heq] at hm
  · intro ht
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts ht
    have heq := P.part_eq_of_mem ht hx
    have hm := NoncrossingPartition.part_mem_parts (blockPartition s) x
    rwa [hsame x, heq] at hm

private theorem partitionBlock_blockPartition {n : ℕ} (s : EndpointBlock n) :
    partitionBlock (blockPartition s) (blockPartition_good s).1 (blockPartition_good s).2 = s := by
  apply Subtype.ext
  exact blockPartition_part_mem s 0 s.property.1

private noncomputable def indecomposableEquiv (n : ℕ) :
    {P : Finpartition (Finset.univ : Finset (Fin (n + 2))) //
      IsNoncrossingNonnesting P ∧ IsIndecomposablePartition P} ≃
    {σ : Equiv.Perm (Fin (n + 2)) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧ IsIndecomposablePerm σ} where
  toFun P := by
    let s := partitionBlock P.val P.property.1 P.property.2
    have havoid := avoids_of_cut_unique (pathPerm s) (pathPerm_cut_unique s) (pathPerm_no_fixed s)
    exact ⟨pathPerm s, havoid.1, havoid.2, pathPerm_indecomposable s⟩
  invFun σ := by
    let s := permBlock σ.val (avoider_no_fixed σ.val σ.property.1 σ.property.2.2)
    exact ⟨blockPartition s, blockPartition_good s⟩
  left_inv P := by
    apply Subtype.ext
    dsimp
    rw [permBlock_pathPerm, blockPartition_partitionBlock]
  right_inv σ := by
    apply Subtype.ext
    dsimp
    rw [partitionBlock_blockPartition]
    exact (perm_eq_pathPerm σ.val σ.property.1 σ.property.2.1 σ.property.2.2).symm

private theorem one_point_equiv :
    Nonempty ({P : Finpartition (Finset.univ : Finset (Fin 1)) //
      IsNoncrossingNonnesting P ∧ IsIndecomposablePartition P} ≃
    {σ : Equiv.Perm (Fin 1) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧ IsIndecomposablePerm σ}) := by
  have hparts (P : Finpartition (Finset.univ : Finset (Fin 1))) :
      P.parts = {Finset.univ} := by
    ext s
    constructor
    · intro hs
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hs
      apply Finset.mem_singleton.mpr
      exact Finset.eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx)
    · intro hs
      have hs' := Finset.mem_singleton.mp hs
      subst s
      obtain ⟨t, ht, hzero⟩ := P.exists_mem (Finset.mem_univ (0 : Fin 1))
      have ht' : t = Finset.univ := Finset.eq_univ_of_forall
        (fun y => Subsingleton.elim (0 : Fin 1) y ▸ hzero)
      rwa [ht'] at ht
  let _ : Subsingleton (Finpartition (Finset.univ : Finset (Fin 1))) :=
    ⟨fun P Q => Finpartition.ext ((hparts P).trans (hparts Q).symm)⟩
  let P : Finpartition (Finset.univ : Finset (Fin 1)) := Finpartition.indiscrete (by simp)
  have hP : IsNoncrossingNonnesting P ∧ IsIndecomposablePartition P := by
    refine ⟨⟨NoncrossingPartition.isNoncrossing_of_le_three (by decide) P, ?_⟩, ?_⟩
    · intro a b c d hab _ _
      exact hab.1.ne (Subsingleton.elim a b)
    · intro k hk hkn; omega
  let σ := Equiv.refl (Fin 1)
  have h321 : ¬ HasPattern σ pat321 := by
    rintro ⟨e, he, _⟩
    exact (he 0 1 (by decide)).ne (Subsingleton.elim (e 0) (e 1))
  have h3412 : ¬ HasPattern σ pat3412 := by
    rintro ⟨e, he, _⟩
    exact (he 0 1 (by decide)).ne (Subsingleton.elim (e 0) (e 1))
  have hi : IsIndecomposablePerm σ := by intro k hk hkn; omega
  exact ⟨{ toFun := fun _ => ⟨σ, h321, h3412, hi⟩
           invFun := fun _ => ⟨P, hP⟩
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => Subsingleton.elim _ _ }⟩

/-- **Proposition 9**: the indecomposable, noncrossing,
nonnesting set partitions of `[n]` are in bijection with the
indecomposable permutations in `Sₙ(321, 3412)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 9. -/
public theorem indecomposable_ncnn_equiv_avoid_321_3412 (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ({P : Finpartition (Finset.univ : Finset (Fin n)) //
        IsNoncrossingNonnesting P ∧ IsIndecomposablePartition P} ≃
      {σ : Equiv.Perm (Fin n) //
        ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧ IsIndecomposablePerm σ}) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact one_point_equiv
    | succ n => exact ⟨indecomposableEquiv n⟩

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

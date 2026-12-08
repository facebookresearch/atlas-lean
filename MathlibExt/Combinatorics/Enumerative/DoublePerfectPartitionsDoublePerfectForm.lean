/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions

/-!
# Lee's form of double-perfect partitions

This module proves the decomposition of a double-perfect partition of order one into
ones, twos, and a scaled perfect partition associated with an ordered factorization.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Proposition 1 (Lee), display (3) (`integers-2025-A109-prop-1`).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem one_two_form (s : Multiset ℕ) (hs : ∀ a ∈ s, a = 1 ∨ a = 2) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.count 2) 2 := by
  have hf : s.filter (fun a => ¬a = 1) = s.filter (· = 2) := by
    apply Multiset.filter_congr
    intro a ha
    rcases hs a ha with rfl | rfl <;> decide
  rw [← Multiset.filter_eq', ← Multiset.filter_eq', ← hf]
  exact (Multiset.filter_add_not (p := fun a => a = 1) s).symm

private theorem sum_two_form (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a)
    (hsum : s.sum = 2) : s = {1, 1} ∨ s = {2} := by
  have hf := one_two_form s fun a ha => by
    have := hs a ha
    have := Multiset.le_sum_of_mem ha
    omega
  have he : s.count 1 + 2 * s.count 2 = 2 := by
    rw [hf, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at hsum
    simpa [Nat.mul_comm] using hsum
  have hc : (s.count 1 = 2 ∧ s.count 2 = 0) ∨ (s.count 1 = 0 ∧ s.count 2 = 1) := by omega
  rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left
    simpa [h₁, h₂] using hf
  · right
    simpa [h₁, h₂] using hf

private theorem initial_multiplicities (N : ℕ) (hN : 4 ≤ N) (l : Multiset ℕ)
    (hl : IsDoublePerfectOfOrder 1 N l) : 2 ≤ l.count 1 ∧ 1 ≤ l.count 2 := by
  have hc := hl.2.2 2 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
  rw [ite_eq_left (show 1 + 1 ≤ 2 ∧ 2 + 1 + 1 ≤ N by omega)] at hc
  obtain ⟨s, t, hst, he⟩ := Finset.card_eq_two.mp hc
  have hs : s ≤ l ∧ s.sum = 2 := by
    have hm : s ∈ l.powerset.toFinset.filter (fun u => u.sum = 2) := by rw [he]; simp
    simpa using hm
  have ht : t ≤ l ∧ t.sum = 2 := by
    have hm : t ∈ l.powerset.toFinset.filter (fun u => u.sum = 2) := by rw [he]; simp
    simpa using hm
  have hsf := sum_two_form s (fun a ha => hl.1 a (Multiset.mem_of_le hs.1 ha)) hs.2
  have htf := sum_two_form t (fun a ha => hl.1 a (Multiset.mem_of_le ht.1 ha)) ht.2
  rcases hsf with rfl | rfl <;> rcases htf with rfl | rfl
  · exact (hst rfl).elim
  · constructor
    · exact Multiset.le_count_iff_replicate_le.mpr (by simpa using hs.1)
    · exact Multiset.le_count_iff_replicate_le.mpr (by simpa using ht.1)
  · constructor
    · exact Multiset.le_count_iff_replicate_le.mpr (by simpa using ht.1)
    · exact Multiset.le_count_iff_replicate_le.mpr (by simpa using hs.1)
  · exact (hst rfl).elim

private theorem three_subsums (l u v w : Multiset ℕ) (k : ℕ)
    (hu : u ≤ l ∧ u.sum = k) (hv : v ≤ l ∧ v.sum = k) (hw : w ≤ l ∧ w.sum = k)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : 3 ≤ subpartitionCount l k := by
  have hsub : ({u, v, w} : Finset (Multiset ℕ)) ⊆
      l.powerset.toFinset.filter (fun s => s.sum = k) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using hu
    · simpa using hv
    · simpa using hw
  have hcard := Finset.card_le_card hsub
  simpa [subpartitionCount, huv, huw, hvw] using hcard

private theorem ones_twos_le (l : Multiset ℕ) (a b : ℕ)
    (ha : a ≤ l.count 1) (hb : b ≤ l.count 2) :
    Multiset.replicate a 1 + Multiset.replicate b 2 ≤ l := by
  apply Multiset.le_iff_count.mpr
  intro x
  by_cases h₁ : x = 1
  · subst x
    simpa [Multiset.count_replicate] using ha
  · by_cases h₂ : x = 2
    · subst x
      simpa [Multiset.count_replicate] using hb
    · simp [Multiset.count_replicate, Ne.symm h₁, Ne.symm h₂]

private theorem twos_restriction (N : ℕ) (hN : 4 ≤ N) (l : Multiset ℕ)
    (hl : IsDoublePerfectOfOrder 1 N l) : l.count 1 ≠ 3 → l.count 2 = 1 := by
  intro hne
  obtain ⟨h₁, h₂⟩ := initial_multiplicities N hN l hl
  by_contra hq
  have h₂' : 2 ≤ l.count 2 := by omega
  have hbig := ones_twos_le l 2 2 h₁ h₂'
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hbig
  have hn := hl.2.1
  rw [ht, Multiset.sum_add] at hn
  have hN' : 6 ≤ N := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hn
    omega
  have hc := hl.2.2 4 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
  rw [ite_eq_left (show 1 + 1 ≤ 4 ∧ 4 + 1 + 1 ≤ N by omega)] at hc
  by_cases h₄ : 4 ≤ l.count 1
  · have hu : ({1, 1, 1, 1} : Multiset ℕ) ≤ l := by
      simpa using Multiset.le_count_iff_replicate_le.mp h₄
    have hv : ({1, 1, 2} : Multiset ℕ) ≤ l := by
      simpa using ones_twos_le l 2 1 h₁ h₂
    have hw : ({2, 2} : Multiset ℕ) ≤ l := by
      simpa using Multiset.le_count_iff_replicate_le.mp h₂'
    have h := three_subsums l {1, 1, 1, 1} {1, 1, 2} {2, 2} 4
      ⟨hu, by decide⟩ ⟨hv, by decide⟩ ⟨hw, by decide⟩ (by decide) (by decide) (by decide)
    omega
  · have h₁' : l.count 1 = 2 := by omega
    have h₃ : 3 ∈ l := by
      by_contra hn₃
      have hc₃ := hl.2.2 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
      rw [ite_eq_left (show 1 + 1 ≤ 3 ∧ 3 + 1 + 1 ≤ N by omega)] at hc₃
      have hsub : l.powerset.toFinset.filter (fun s => s.sum = 3) ⊆
          ({({1, 2} : Multiset ℕ)} : Finset (Multiset ℕ)) := by
        intro s hs
        have hs' : s ≤ l ∧ s.sum = 3 := by simpa using hs
        have hf := one_two_form s fun a ha => by
          have hp := hl.1 a (Multiset.mem_of_le hs'.1 ha)
          have hb := Multiset.le_sum_of_mem ha
          have hna : a ≠ 3 := fun he => hn₃ (he ▸ Multiset.mem_of_le hs'.1 ha)
          omega
        have hs₁ := Multiset.le_iff_count.mp hs'.1 1
        rw [h₁'] at hs₁
        have he := hs'.2
        rw [hf, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at he
        simp only [smul_eq_mul, mul_one] at he
        have he₁ : s.count 1 = 1 := by omega
        have he₂ : s.count 2 = 1 := by omega
        rw [Finset.mem_singleton]
        simpa [he₁, he₂] using hf
      have hh := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hh
      change subpartitionCount l 3 ≤ 1 at hh
      omega
    have hu : ({1, 1, 2} : Multiset ℕ) ≤ l := by
      simpa using ones_twos_le l 2 1 h₁ h₂
    have hv : ({2, 2} : Multiset ℕ) ≤ l := by
      simpa using Multiset.le_count_iff_replicate_le.mp h₂'
    have hw : ({1, 3} : Multiset ℕ) ≤ l := by
      apply (Multiset.cons_le_of_notMem (by decide : 1 ∉ ({3} : Multiset ℕ))).mpr
      exact ⟨Multiset.count_pos.mp (by omega), by simpa using h₃⟩
    have h := three_subsums l {1, 1, 2} {2, 2} {1, 3} 4
      ⟨hu, by decide⟩ ⟨hv, by decide⟩ ⟨hw, by decide⟩ (by decide) (by decide) (by decide)
    omega

private theorem perfect_ones (q : ℕ) : IsPerfectPartition q (Multiset.replicate q 1) := by
  apply isPerfectPartition_iff_existsUnique.mpr
  refine ⟨by simp, fun k hk => ⟨Multiset.replicate k 1, ⟨?_, by simp⟩, ?_⟩⟩
  · exact Multiset.le_replicate_iff.mpr ⟨k, hk, rfl⟩
  · intro s hs
    obtain ⟨j, _, rfl⟩ := Multiset.le_replicate_iff.mp hs.1
    have hj : j = k := by simpa using hs.2
    simp [hj]

private theorem perfect_one_twos (q : ℕ) :
    IsPerfectPartition (1 + 2 * q) ({1} + Multiset.replicate q 2) := by
  apply isPerfectPartition_iff_existsUnique.mpr
  refine ⟨by simp [Nat.mul_comm], fun k hk => ?_⟩
  let s := Multiset.replicate (k % 2) 1 + Multiset.replicate (k / 2) 2
  have h₁ : k % 2 ≤ 1 := by omega
  have h₂ : k / 2 ≤ q := by omega
  have hs : s ≤ {1} + Multiset.replicate q 2 := by
    apply add_le_add
    · simpa using (Multiset.replicate_le_replicate 1).mpr h₁
    · exact (Multiset.replicate_le_replicate 2).mpr h₂
  refine ⟨s, ⟨hs, by simp [s, Nat.mul_comm]; omega⟩, ?_⟩
  intro t ht
  have hf := one_two_form t fun a ha => by
    have := Multiset.mem_of_le ht.1 ha
    rcases Multiset.mem_add.mp this with h | h
    · exact Or.inl (Multiset.mem_singleton.mp h)
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
  have hc : t.count 1 ≤ 1 := by
    simpa [Multiset.count_replicate] using Multiset.le_iff_count.mp ht.1 1
  have he : t.count 1 + 2 * t.count 2 = k := by
    have hsum := ht.2
    rw [hf, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at hsum
    simpa [Nat.mul_comm] using hsum
  have h₁' : t.count 1 = k % 2 := by omega
  have h₂' : t.count 2 = k / 2 := by omega
  simpa [s, h₁', h₂'] using hf

private theorem double_perfect_base (q₁ q₂ : ℕ) (h₁ : 2 ≤ q₁) (h₂ : 1 ≤ q₂)
    (hq : q₁ ≠ 3 → q₂ = 1) :
    IsDoublePerfectOfOrder 1 (q₁ + 2 * q₂)
      (Multiset.replicate q₁ 1 + Multiset.replicate q₂ 2) := by
  by_cases h₃ : q₁ = 3
  · subst q₁
    refine ((isTypeADoublePerfect_iff 1 (3 + 2 * q₂) (by decide) (by omega) _).mpr ?_).1
    refine ⟨{1} + Multiset.replicate q₂ 2, ?_, Or.inl ⟨by simp [Multiset.count_replicate], ?_⟩⟩
    · convert perfect_one_twos q₂ using 1; omega
    · simp [Multiset.replicate_succ, add_comm, add_assoc]
  · have := hq h₃
    subst q₂
    refine ((isTypeADoublePerfect_iff 1 (q₁ + 2 * 1) (by decide) (by omega) _).mpr ?_).1
    refine ⟨Multiset.replicate q₁ 1, ?_,
      Or.inr ⟨by simpa using (show q₁ ≠ 1 by omega), by simp [Multiset.mem_replicate]⟩⟩
    convert perfect_ones q₁ using 1; omega

private theorem small_submultiset (b s u : Multiset ℕ) (k : ℕ)
    (hs : ∀ a ∈ s, k < a) (hu : u ≤ b + s) (hsum : u.sum = k) : u ≤ b := by
  apply Multiset.le_iff_count.mpr
  intro a
  by_cases ha : a ∈ u
  · have hle := Multiset.le_sum_of_mem ha
    have hn : a ∉ s := fun h => by have := hs a h; omega
    have hc := Multiset.le_iff_count.mp hu a
    simpa [Multiset.count_eq_zero_of_notMem hn] using hc
  · simp [Multiset.count_eq_zero_of_notMem ha]

private theorem small_counts (b s : Multiset ℕ) (k : ℕ)
    (hs : ∀ a ∈ s, k < a) : subpartitionCount (b + s) k = subpartitionCount b k := by
  unfold subpartitionCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
  constructor
  · rintro ⟨hu, hsum⟩
    exact ⟨small_submultiset b s u k hs hu hsum, hsum⟩
  · rintro ⟨hu, hsum⟩
    exact ⟨hu.trans (Multiset.le_add_right _ _), hsum⟩

private theorem smallest_tail (n N : ℕ) (hn : 4 ≤ n) (b s : Multiset ℕ)
    (hb : IsDoublePerfectOfOrder 1 n b) (hl : IsDoublePerfectOfOrder 1 N (b + s))
    (hdis : Disjoint b s) (d : ℕ) (hd : d ∈ s) (hmin : ∀ a ∈ s, d ≤ a)
    (hd₃ : 3 ≤ d) : d = n - 1 := by
  have hsum := hl.2.1
  rw [Multiset.sum_add, hb.2.1] at hsum
  have hds := Multiset.le_sum_of_mem hd
  have hdN : d + 2 ≤ N := by omega
  have hglobal := hl.2.2 d (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [ite_eq_left (show 1 + 1 ≤ d ∧ d + 1 + 1 ≤ N by omega)] at hglobal
  have hnot : d ∉ b := fun h => Multiset.disjoint_left.mp hdis h hd
  have hlow : n - 1 ≤ d := by
    by_contra hlt
    have hc := hb.2.2 d (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [ite_eq_left (show 1 + 1 ≤ d ∧ d + 1 + 1 ≤ n by omega)] at hc
    let p := b.powerset.toFinset.filter (fun u => u.sum = d)
    have hnmem : ({d} : Multiset ℕ) ∉ p := by
      intro hu
      have hu' : ({d} : Multiset ℕ) ≤ b ∧ ({d} : Multiset ℕ).sum = d := by
        simpa [p] using hu
      exact hnot (Multiset.mem_of_le hu'.1 (by simp))
    have hsub : insert ({d} : Multiset ℕ) p ⊆
        (b + s).powerset.toFinset.filter (fun u => u.sum = d) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
        exact ⟨(Multiset.singleton_le.mpr hd).trans (Multiset.le_add_left _ _), by simp⟩
      · have hu' : u ≤ b ∧ u.sum = d := by simpa [p] using hu
        simpa using And.intro (hu'.1.trans (Multiset.le_add_right b s)) hu'.2
    have hh := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnmem] at hh
    change subpartitionCount b d + 1 ≤ subpartitionCount (b + s) d at hh
    omega
  have hupp : d ≤ n - 1 := by
    by_contra hlt
    have hc := hb.2.2 (n - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [ite_eq_right (show ¬(1 + 1 ≤ n - 1 ∧ n - 1 + 1 + 1 ≤ n) by omega)] at hc
    have hg := hl.2.2 (n - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [ite_eq_left (show 1 + 1 ≤ n - 1 ∧ n - 1 + 1 + 1 ≤ N by omega),
      small_counts b s (n - 1) (fun a ha => by have := hmin a ha; omega)] at hg
    omega
  omega

private theorem tail_factorization (n N : ℕ) (hn : 4 ≤ n) (b s : Multiset ℕ)
    (hb : IsDoublePerfectOfOrder 1 n b) (hl : IsDoublePerfectOfOrder 1 N (b + s))
    (hdis : Disjoint b s) (hs : ∀ a ∈ s, 3 ≤ a) :
    ∃ qs : List ℕ, (∀ q ∈ qs, 1 ≤ q) ∧
      b + s = b + (perfectPartitionOfFactorization (qs.map (· + 1))).map ((n - 1) * ·) := by
  by_cases hz : s = 0
  · subst s
    exact ⟨[], by simp, by simp [perfectPartitionOfFactorization]⟩
  obtain ⟨d, hd, hmin⟩ := Multiset.exists_min_image id hz
  have he := smallest_tail n N hn b s hb hl hdis d hd hmin (hs d hd)
  subst d
  let q := s.count (n - 1)
  let t := s.filter (fun a => ¬a = n - 1)
  have hq : 1 ≤ q := Multiset.count_pos.mpr hd
  have hsplit : s = Multiset.replicate q (n - 1) + t := by
    simpa only [Multiset.filter_eq', q, t] using
      (Multiset.filter_add_not (p := fun a => a = n - 1) s).symm
  let b' := b + Multiset.replicate q (n - 1)
  let n' := n + q * (n - 1)
  have hn' : 4 ≤ n' := by dsimp [n']; omega
  have hb' : IsDoublePerfectOfOrder 1 n' b' :=
    isDoublePerfectOfOrder_add_replicate 1 n (by decide) (by omega) b hb q
  have hwhole : b + s = b' + t := by rw [hsplit, ← add_assoc]
  have hl' : IsDoublePerfectOfOrder 1 N (b' + t) := hwhole ▸ hl
  have hdis' : Disjoint b' t := by
    apply Multiset.disjoint_left.mpr
    intro a ha hat
    obtain ⟨has, hne⟩ := Multiset.mem_filter.mp hat
    rcases Multiset.mem_add.mp ha with hab | hab
    · exact Multiset.disjoint_left.mp hdis hab has
    · exact hne (Multiset.eq_of_mem_replicate hab)
  have ht : ∀ a ∈ t, 3 ≤ a := fun a ha => hs a (Multiset.mem_filter.mp ha).1
  obtain ⟨qs, hqs, hform⟩ := tail_factorization n' N hn' b' t hb' hl' hdis' ht
  refine ⟨q :: qs, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hq
    · exact hqs a ha
  · have hscale : n' - 1 = (n - 1) * (q + 1) := by
      dsimp [n']
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (n - 1) q]
      omega
    rw [hwhole, hform]
    simp only [List.map_cons, perfectPartitionOfFactorization, Nat.add_sub_cancel,
      Multiset.map_add, Multiset.map_replicate, Nat.mul_one, Multiset.map_map,
      hscale, Function.comp_def, Nat.mul_assoc, b', add_assoc]
termination_by s.card
decreasing_by
  have hh := congrArg Multiset.card hsplit
  simp only [Multiset.card_add, Multiset.card_replicate] at hh
  dsimp [t] at hh
  omega

/-- **Lee's form of double-perfect partitions.** Let $N \ge 4$ and let $\lambda$ be a
double-perfect partition of $N$ of order $1$. Then there are integers $q_1 \ge 2$ and
$q_2 \ge 1$, with $q_2 = 1$ unless $q_1 = 3$, an integer $k \ge 2$ and integers
$q_3, \dots, q_k \ge 1$ such that, with $B = q_1 + 2q_2 - 1$,
$\lambda = (1^{q_1}, 2^{q_2}, B^{q_3}, (B(q_3+1))^{q_4}, \dots,
(B(q_3+1) \cdots (q_{k-1}+1))^{q_k})$ (for $k = 2$ the only parts are $1$ and $2$). That is, the
parts other than $1^{q_1}$ and $2^{q_2}$ are $B$ times the parts of the perfect partition
$(1^{q_3}, (q_3+1)^{q_4}, \dots, ((q_3+1) \cdots (q_{k-1}+1))^{q_k})$ attached to the ordered
factorization $(q_3+1)(q_4+1) \cdots (q_k+1)$.

The hypothesis $N \ge 4$ is needed: $(1^3)$ is a double-perfect partition of $3$ of order $1$
but has no part $2$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Proposition 1 (Lee), display (3) (`integers-2025-A109-prop-1`). -/
public theorem doublePerfect_form (N : ℕ) (hN : 4 ≤ N) (l : Multiset ℕ)
    (hl : IsDoublePerfectOfOrder 1 N l) :
    ∃ q₁ q₂ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ 1 ≤ q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧ (q₁ ≠ 3 → q₂ = 1) ∧
      l = Multiset.replicate q₁ 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 2 * q₂ - 1) * ·) := by
  obtain ⟨h₁, h₂⟩ := initial_multiplicities N hN l hl
  have hq := twos_restriction N hN l hl
  let b := Multiset.replicate (l.count 1) 1 + Multiset.replicate (l.count 2) 2
  obtain ⟨s, hsplit⟩ := Multiset.le_iff_exists_add.mp (ones_twos_le l
    (l.count 1) (l.count 2) le_rfl le_rfl)
  have hs₁ : s.count 1 = 0 := by
    have hh := congrArg (Multiset.count 1) hsplit
    simp only [Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate] at hh
    omega
  have hs₂ : s.count 2 = 0 := by
    have hh := congrArg (Multiset.count 2) hsplit
    simp only [Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate] at hh
    omega
  have hdis : Disjoint b s := by
    apply Multiset.disjoint_left.mpr
    intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · have he := Multiset.eq_of_mem_replicate ha
      subst a
      exact Multiset.count_eq_zero.mp hs₁
    · have he := Multiset.eq_of_mem_replicate ha
      subst a
      exact Multiset.count_eq_zero.mp hs₂
  have hs : ∀ a ∈ s, 3 ≤ a := by
    intro a ha
    have hp := hl.1 a (Multiset.mem_of_le (hsplit.symm ▸ Multiset.le_add_left s b) ha)
    have hn₁ : a ≠ 1 := fun he => Multiset.count_eq_zero.mp hs₁ (he ▸ ha)
    have hn₂ : a ≠ 2 := fun he => Multiset.count_eq_zero.mp hs₂ (he ▸ ha)
    omega
  have hb := double_perfect_base (l.count 1) (l.count 2) h₁ h₂ hq
  have hl' : IsDoublePerfectOfOrder 1 N (b + s) := hsplit ▸ hl
  obtain ⟨qs, hqs, he⟩ := tail_factorization (l.count 1 + 2 * l.count 2) N
    (by omega) b s hb hl' hdis hs
  exact ⟨l.count 1, l.count 2, qs, h₁, h₂, hqs, hq, hsplit.trans he⟩

end

end MetaMathlibExt

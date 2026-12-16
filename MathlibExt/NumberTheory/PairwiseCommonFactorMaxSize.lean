/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Largest sets with pairwise common factors containing `N`

We prove the upper bound in Erdős Problem 534. The odd case follows the strategy of
Ahlswede and Khachatrian, *Sets of integers with pairwise common divisor and a factor from a
specified set of primes*, Acta Arith. 75 (1996), no. 3, 259–276, Theorem 1 and §§2–5.
We count fibers of prime supports instead of using primitive generators. Once only 2 and
prime factors of `N` remain, the final cutoff uses complete periods and parity reflection.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PairwiseCommonFactorSetErdosProblem534Wanted

/-- `A ⊆ {1, …, N}` contains `N` and any two distinct elements of `A` have a common factor. -/
def IsPairwiseNonCoprimeWithTop (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ N ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 < Nat.gcd a b

/-- For a prime factor `q` of `N`, with `q₁ < ⋯ < qⱼ = q` the prime factors of `N` up to `q`: the
integers in `[1, N]` that are multiples of at least one of `2 q₁, …, 2 qⱼ, q₁ ⋯ qⱼ`. -/
def ahlswedeKhachatrianSet (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m =>
    (∏ p ∈ N.primeFactors.filter (· ≤ q), p) ∣ m ∨
      ∃ p ∈ N.primeFactors.filter (· ≤ q), 2 * p ∣ m

/-- For `N ≥ 2`, one prime factor `q` of `N` gives a bound for every admissible `A`: its cardinality
is at most that of the union of multiples in `[1, N]` of the product of the prime factors through
`q` and the numbers `2 * p` for prime factors `p` through `q`. -/
def pairwiseCommonFactorMaxSize : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ q ∈ N.primeFactors, ∀ A : Finset ℕ, IsPairwiseNonCoprimeWithTop N A →
    A.card ≤ (ahlswedeKhachatrianSet N q).card

private theorem mem_top_interval {N a : ℕ} {A : Finset ℕ}
    (hA : IsPairwiseNonCoprimeWithTop N A) (ha : a ∈ A) : 1 ≤ a ∧ a ≤ N :=
  Finset.mem_Icc.mp (hA.1 ha)

private theorem gcd_with_top {N a : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : IsPairwiseNonCoprimeWithTop N A) (ha : a ∈ A) : 1 < Nat.gcd a N := by
  by_cases h : a = N
  · subst a
    rw [Nat.gcd_self]
    omega
  · exact hA.2.2 a ha N hA.2.1 h

private theorem one_lt_of_mem_family {N a : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : IsPairwiseNonCoprimeWithTop N A) (ha : a ∈ A) : 1 < a := by
  exact (gcd_with_top hN hA ha).trans_le
    (Nat.gcd_le_left N (mem_top_interval hA ha).1)

private theorem common_prime_iff_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ p, p ∈ a.primeFactors ∧ p ∈ b.primeFactors) ↔ 1 < Nat.gcd a b := by
  rw [← Nat.nonempty_primeFactors, Nat.primeFactors_gcd ha hb]
  simp [Finset.Nonempty]

private theorem supports_intersect {N a b : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : IsPairwiseNonCoprimeWithTop N A) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ p, p ∈ a.primeFactors ∧ p ∈ b.primeFactors := by
  apply (common_prime_iff_gcd (one_lt_of_mem_family hN hA ha).ne_bot
    (one_lt_of_mem_family hN hA hb).ne_bot).2
  by_cases hab : a = b
  · simpa [hab] using one_lt_of_mem_family hN hA hb
  · exact hA.2.2 a ha b hb hab

private theorem support_meets_top {N a : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : IsPairwiseNonCoprimeWithTop N A) (ha : a ∈ A) :
    ∃ p, p ∈ a.primeFactors ∧ p ∈ N.primeFactors :=
  supports_intersect hN hA ha hA.2.1

private theorem comparator_of_singleton_prefix {N q : ℕ}
    (hq : N.primeFactors.filter (· ≤ q) = {q}) :
    ahlswedeKhachatrianSet N q = (Finset.Icc 1 N).filter (q ∣ ·) := by
  ext n
  simp only [ahlswedeKhachatrianSet, hq, Finset.prod_singleton, Finset.mem_filter,
    Finset.mem_singleton, exists_eq_left]
  exact and_congr_right fun _ ↦ or_iff_left_of_imp fun hd ↦ (dvd_mul_left q 2).trans hd

private theorem even_case {N : ℕ} (hN : 2 ≤ N) (he : 2 ∣ N) :
    ∃ q ∈ N.primeFactors, ∀ A : Finset ℕ, IsPairwiseNonCoprimeWithTop N A →
      A.card ≤ (ahlswedeKhachatrianSet N q).card := by
  have h2 : 2 ∈ N.primeFactors := Nat.prime_two.mem_primeFactors he (by omega)
  refine ⟨2, h2, fun A hA ↦ ?_⟩
  have hprefix : N.primeFactors.filter (· ≤ 2) = {2} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hp ↦ le_antisymm hp.2 (Nat.prime_of_mem_primeFactors hp.1).two_le,
      fun hp ↦ by subst p; exact ⟨h2, le_rfl⟩⟩
  rw [comparator_of_singleton_prefix hprefix]
  refine Finset.card_le_card_of_injOn (fun a ↦ 2 * (a / 2)) ?_ ?_
  · intro a ha
    have ha' : a ∈ A := ha
    have hlow := one_lt_of_mem_family hN hA ha'
    have hu := (mem_top_interval hA ha').2
    change 2 * (a / 2) ∈ (Finset.Icc 1 N).filter (2 ∣ ·)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      dvd_mul_right 2 (a / 2)⟩
  · intro a ha b hb hab
    change 2 * (a / 2) = 2 * (b / 2) at hab
    by_contra hne
    have hg := hA.2.2 a ha b hb hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have heq : b = a + 1 := by omega
      rw [heq] at hg
      simp [Nat.add_comm a 1] at hg
    · have heq : a = b + 1 := by omega
      rw [heq] at hg
      simp [Nat.add_comm b 1] at hg

private theorem singleton_case {N q : ℕ} (hN : 2 ≤ N) (hq : N.primeFactors = {q}) :
    ∃ r ∈ N.primeFactors, ∀ A : Finset ℕ, IsPairwiseNonCoprimeWithTop N A →
      A.card ≤ (ahlswedeKhachatrianSet N r).card := by
  refine ⟨q, by simp [hq], fun A hA ↦ ?_⟩
  have hprefix : N.primeFactors.filter (· ≤ q) = {q} := by simp [hq]
  rw [comparator_of_singleton_prefix hprefix]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨p, hpa, hpN⟩ := support_meets_top hN hA ha
  have hp : p = q := by simpa [hq] using hpN
  exact Finset.mem_filter.mpr ⟨hA.1 ha, hp ▸ Nat.dvd_of_mem_primeFactors hpa⟩



open Finset

private def Meets (s t : Finset ℕ) : Prop := ∃ p ∈ s, p ∈ t

private theorem Meets.symm {s t : Finset ℕ} (h : Meets s t) : Meets t s := by
  obtain ⟨p, hps, hpt⟩ := h
  exact ⟨p, hpt, hps⟩

private theorem Meets.mono {s t u v : Finset ℕ} (h : Meets s t) (hs : s ⊆ u) (ht : t ⊆ v) :
    Meets u v := by
  obtain ⟨p, hps, hpt⟩ := h
  exact ⟨p, hs hps, ht hpt⟩

private def Admissible (Q D : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ s ∈ F, s ⊆ D ∧ Meets s Q) ∧ ∀ s ∈ F, ∀ t ∈ F, Meets s t

private def SupportUpward (D : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ s ∈ F, ∀ t, s ⊆ t → t ⊆ D → t ∈ F

private def trace (D : Finset ℕ) (x : ℕ) : Finset ℕ := x.primeFactors ∩ D

private theorem trace_subset (D : Finset ℕ) (x : ℕ) : trace D x ⊆ D := inter_subset_right

private def counted (N : ℕ) (D : Finset ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  (Icc 1 N).filter fun x ↦ trace D x ∈ F

private theorem mem_counted {N x : ℕ} {D : Finset ℕ} {F : Finset (Finset ℕ)} :
    x ∈ counted N D F ↔ x ∈ Icc 1 N ∧ trace D x ∈ F := mem_filter

private abbrev weight (N : ℕ) (D : Finset ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  (counted N D F).card

private theorem weight_mono {N : ℕ} {D : Finset ℕ} {F G : Finset (Finset ℕ)} (h : F ⊆ G) :
    weight N D F ≤ weight N D G :=
  card_le_card fun _ hx ↦ mem_counted.mpr ⟨(mem_counted.mp hx).1, h (mem_counted.mp hx).2⟩

private def upClosure (D : Finset ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  D.powerset.filter fun t ↦ ∃ s ∈ F, s ⊆ t

private theorem mem_upClosure {D s : Finset ℕ} {F : Finset (Finset ℕ)} :
    s ∈ upClosure D F ↔ s ⊆ D ∧ ∃ t ∈ F, t ⊆ s := by
  simp [upClosure]

private theorem subset_upClosure {D : Finset ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ s ∈ F, s ⊆ D) : F ⊆ upClosure D F :=
  fun s hs ↦ mem_upClosure.mpr ⟨hF s hs, s, hs, Subset.rfl⟩

private theorem Admissible.upClosure {Q D : Finset ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible Q D F) : Admissible Q D (upClosure D F) := by
  constructor
  · intro s hs
    obtain ⟨hsD, t, htF, hts⟩ := mem_upClosure.mp hs
    exact ⟨hsD, (hF.1 t htF).2.mono hts Subset.rfl⟩
  · intro s hs t ht
    obtain ⟨_, u, huF, hus⟩ := mem_upClosure.mp hs
    obtain ⟨_, v, hvF, hvt⟩ := mem_upClosure.mp ht
    exact (hF.2 u huF v hvF).mono hus hvt

private theorem upward_of_upClosure_eq {D : Finset ℕ} {F : Finset (Finset ℕ)}
    (h : upClosure D F = F) : SupportUpward D F := by
  intro s hs t hst htD
  rw [← h]
  exact mem_upClosure.mpr ⟨htD, s, hs, hst⟩

private noncomputable def admissibleFamilies (Q D : Finset ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact D.powerset.powerset.filter (Admissible Q D)

private theorem mem_admissibleFamilies {Q D : Finset ℕ} {F : Finset (Finset ℕ)} :
    F ∈ admissibleFamilies Q D ↔ Admissible Q D F := by
  classical
  simp only [admissibleFamilies, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h s hs ↦ mem_powerset.mpr (h.1 s hs).1

private theorem admissible_empty (Q D : Finset ℕ) : Admissible Q D ∅ := by
  constructor <;> simp

private def Optimal (N : ℕ) (Q D : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  Admissible Q D F ∧ ∀ G : Finset (Finset ℕ), Admissible Q D G → weight N D G ≤ weight N D F

private theorem exists_optimal (N : ℕ) (Q D : Finset ℕ) : ∃ F, Optimal N Q D F := by
  obtain ⟨F, hF, hmax⟩ := (admissibleFamilies Q D).exists_max_image (weight N D)
    ⟨∅, mem_admissibleFamilies.mpr (admissible_empty Q D)⟩
  exact ⟨F, mem_admissibleFamilies.mp hF, fun G hG ↦ hmax G (mem_admissibleFamilies.mpr hG)⟩

private def Slice (D : Finset ℕ) (s : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun x ↦ trace D x = s

private def highSlice (D : Finset ℕ) (s : Finset ℕ) (N p : ℕ) : Finset ℕ :=
  (Slice D s N).filter (p ∣ ·)

private theorem card_counted_eq_sum (N : ℕ) (D : Finset ℕ) (F : Finset (Finset ℕ)) :
    weight N D F = ∑ s ∈ F, (Slice D s N).card := by
  unfold weight counted
  rw [← sum_card_fiberwise_eq_card_filter]
  rfl

private theorem trace_insert {D : Finset ℕ} {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    trace (insert p D) x = if p ∣ x then insert p (trace D x) else trace D x := by
  ext q
  by_cases hq : q = p
  · subst q
    by_cases h : p ∣ x <;>
      simp [trace, h, Nat.mem_primeFactors_of_ne_zero hx, hp]
  · by_cases h : p ∣ x <;> simp [trace, h, hq]

private theorem notMem_trace_of_notMem {D : Finset ℕ} {p x : ℕ} (hp : p ∉ D) :
    p ∉ trace D x := fun h ↦ hp (trace_subset D x h)

private def low (D : Finset ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.filter (· ⊆ D)

private def critical (D : Finset ℕ) (F : Finset (Finset ℕ)) (p : ℕ) : Finset (Finset ℕ) :=
  D.powerset.filter fun s ↦ s ∉ F ∧ insert p s ∈ F

private theorem mem_low {D s : Finset ℕ} {F : Finset (Finset ℕ)} :
    s ∈ low D F ↔ s ∈ F ∧ s ⊆ D := mem_filter

private theorem mem_critical {D s : Finset ℕ} {F : Finset (Finset ℕ)} {p : ℕ} :
    s ∈ critical D F p ↔ s ⊆ D ∧ s ∉ F ∧ insert p s ∈ F := by simp [critical]

private theorem low_disjoint_critical (D : Finset ℕ) (F : Finset (Finset ℕ)) (p : ℕ) :
    Disjoint (low D F) (critical D F p) := by
  rw [disjoint_left]
  exact fun _ h₀ h₁ ↦ (mem_critical.mp h₁).2.1 (mem_low.mp h₀).1

private theorem counted_insert_partition {N p : ℕ} {D : Finset ℕ} {F : Finset (Finset ℕ)}
    (hp : p.Prime) (hu : SupportUpward (insert p D) F) :
    counted N (insert p D) F = counted N D (low D F) ∪
      (counted N D (critical D F p)).filter (p ∣ ·) := by
  ext x
  rw [mem_counted, mem_union, mem_filter, mem_counted, mem_counted]
  by_cases hx : x ∈ Icc 1 N
  · have hx0 : x ≠ 0 := by have := (mem_Icc.mp hx).1; omega
    simp only [hx, true_and, mem_low, mem_critical, trace_subset, trace_insert hp hx0]
    generalize hs : trace D x = s
    have hsD : s ⊆ D := hs ▸ trace_subset D x
    have hins : s ∈ F → insert p s ∈ F := fun h ↦ hu s h _ (subset_insert _ _)
      (insert_subset_insert _ hsD)
    by_cases hpx : p ∣ x <;> simp [hpx]
    tauto
  · simp [hx]

private theorem weight_insert_partition {N p : ℕ} {D : Finset ℕ} {F : Finset (Finset ℕ)}
    (hp : p.Prime) (hu : SupportUpward (insert p D) F) :
    weight N (insert p D) F = weight N D (low D F) +
      ∑ s ∈ critical D F p, (highSlice D s N p).card := by
  change (counted N (insert p D) F).card = (counted N D (low D F)).card + _
  rw [counted_insert_partition hp hu, card_union_of_disjoint]
  · congr 1
    rw [card_eq_sum_card_fiberwise (f := trace D) (t := critical D F p)
      (fun x hx ↦ (mem_counted.mp (mem_filter.mp hx).1).2)]
    apply sum_congr rfl
    intro s hs
    congr 1
    ext x
    simp only [mem_filter, mem_counted, highSlice, Slice]
    exact ⟨fun ⟨⟨⟨hx, _⟩, hp'⟩, he⟩ ↦ ⟨⟨hx, he⟩, hp'⟩,
      fun ⟨⟨hx, he⟩, hp'⟩ ↦ ⟨⟨⟨hx, he ▸ hs⟩, hp'⟩, he⟩⟩
  · rw [disjoint_left]
    intro x hx hy
    exact disjoint_left.mp (low_disjoint_critical D F p)
      (mem_counted.mp hx).2 (mem_counted.mp (mem_filter.mp hy).1).2

private def LeftClosed (p c : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ s ∈ F, p ∈ s → c ∉ s → insert c (s.erase p) ∈ F

private theorem critical_choice_admissible {Q D : Finset ℕ} {p c : ℕ}
    {F : Finset (Finset ℕ)} (hpD : p ∉ D) (hcD : c ∈ D)
    (hF : Admissible Q (insert p D) F) (hc : LeftClosed p c F)
    (hQ : ∀ s ∈ critical D F p, Meets s Q) (ε : Bool) :
    Admissible Q D (low D F ∪ (critical D F p).filter fun s ↦ decide (c ∈ s) = ε) := by
  have hcross : ∀ s ∈ low D F, ∀ t ∈ critical D F p, Meets s t := by
    intro s hs t ht
    have hsm := mem_low.mp hs
    obtain ⟨a, has, hat⟩ := hF.2 s hsm.1 _ (mem_critical.mp ht).2.2
    have hap : a ≠ p := fun h ↦ hpD (h ▸ hsm.2 has)
    exact ⟨a, has, (mem_insert.mp hat).resolve_left hap⟩
  have hsame : ∀ s ∈ critical D F p, ∀ t ∈ critical D F p,
      decide (c ∈ s) = ε → decide (c ∈ t) = ε → Meets s t := by
    intro s hs t ht hcs hct
    cases ε
    · have hcs' : c ∉ s := by simpa using hcs
      have hct' : c ∉ t := by simpa using hct
      have hcp : c ≠ p := fun h ↦ hpD (h ▸ hcD)
      have hps : p ∉ s := fun h ↦ hpD ((mem_critical.mp hs).1 h)
      have hs' : insert c s ∈ F := by
        simpa [hcp, hcs', hps] using hc _ (mem_critical.mp hs).2.2 (mem_insert_self _ _)
          (by simp [hcp, hcs'])
      obtain ⟨a, has, hat⟩ := hF.2 _ hs' _ (mem_critical.mp ht).2.2
      have hac : a ≠ c := by
        intro ha
        subst a
        exact hct' ((mem_insert.mp hat).resolve_left hcp)
      have hap : a ≠ p := by
        intro ha
        subst a
        exact hps ((mem_insert.mp has).resolve_left hcp.symm)
      exact ⟨a, (mem_insert.mp has).resolve_left hac, (mem_insert.mp hat).resolve_left hap⟩
    · exact ⟨c, by simpa using hcs, by simpa using hct⟩
  constructor
  · intro s hs
    rcases mem_union.mp hs with hs | hs
    · exact ⟨(mem_low.mp hs).2, (hF.1 s (mem_low.mp hs).1).2⟩
    · exact ⟨(mem_critical.mp (mem_filter.mp hs).1).1, hQ s (mem_filter.mp hs).1⟩
  · intro s hs t ht
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · exact hF.2 s (mem_low.mp hs).1 t (mem_low.mp ht).1
    · exact hcross s hs t (mem_filter.mp ht).1
    · exact (hcross t ht s (mem_filter.mp hs).1).symm
    · exact hsame s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 (mem_filter.mp hs).2
        (mem_filter.mp ht).2

private theorem exists_drop_coordinate {N p c : ℕ} {Q D : Finset ℕ} {F : Finset (Finset ℕ)}
    (hp : p.Prime) (hpD : p ∉ D) (hcD : c ∈ D) (hF : Admissible Q (insert p D) F)
    (hu : SupportUpward (insert p D) F) (hc : LeftClosed p c F)
    (hQ : ∀ s ∈ critical D F p, Meets s Q)
    (hcount : ∀ s ∈ critical D F p, 2 * (highSlice D s N p).card ≤ (Slice D s N).card) :
    ∃ G, Admissible Q D G ∧ weight N (insert p D) F ≤ weight N D G := by
  let K := critical D F p
  let K₀ := K.filter (c ∉ ·)
  let K₁ := K.filter (c ∈ ·)
  let w := fun s ↦ (highSlice D s N p).card
  have hsum : (∑ s ∈ K₀, w s) + ∑ s ∈ K₁, w s = ∑ s ∈ K, w s := by
    rw [add_comm, sum_filter_add_sum_filter_not]
  have hchoice : ∀ ε : Bool, ∀ K' : Finset (Finset ℕ),
      K' = K.filter (fun s ↦ decide (c ∈ s) = ε) →
      (∑ s ∈ K, w s) ≤ 2 * (∑ s ∈ K', w s) →
      ∃ G, Admissible Q D G ∧ weight N (insert p D) F ≤ weight N D G := by
    intro ε K' hK' hlarge
    have hsub : K' ⊆ K := hK' ▸ filter_subset _ _
    refine ⟨low D F ∪ K', hK' ▸ critical_choice_admissible hpD hcD hF hc hQ ε, ?_⟩
    have hdisj := (low_disjoint_critical D F p).mono_right hsub
    rw [weight_insert_partition hp hu, card_counted_eq_sum N D (low D F ∪ K'), sum_union hdisj,
      ← card_counted_eq_sum N D (low D F)]
    exact Nat.add_le_add_left (hlarge.trans (by
      rw [mul_sum]
      exact sum_le_sum fun s hs ↦ hcount s (hsub hs))) _
  rcases le_total (∑ s ∈ K₀, w s) (∑ s ∈ K₁, w s) with h | h
  · apply hchoice true K₁ (by simp [K₁])
    omega
  · apply hchoice false K₀ (by simp [K₀])
    omega


/-! ### Left compression on the active prime supports -/

private def exchange (p c : ℕ) (s : Finset ℕ) : Finset ℕ := insert c (s.erase p)

private def moves (p c : ℕ) (F : Finset (Finset ℕ)) (s : Finset ℕ) : Prop :=
  p ∈ s ∧ c ∉ s ∧ exchange p c s ∉ F

private theorem exchange_back {p c : ℕ} {s : Finset ℕ} (hp : p ∈ s) (hc : c ∉ s)
    (hpc : p ≠ c) : exchange c p (exchange p c s) = s := by
  ext a
  simp only [exchange, mem_insert, mem_erase]
  by_cases ha : a = p
  · subst a
    simp [hp]
  · by_cases ha' : a = c
    · subst a
      simp [hpc.symm, hc]
    · simp [ha, ha']

private noncomputable def shifted (p c : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (F.filter fun s ↦ ¬ moves p c F s) ∪ ((F.filter (moves p c F)).image (exchange p c))

private theorem mem_shifted {p c : ℕ} {F : Finset (Finset ℕ)} {s : Finset ℕ} :
    s ∈ shifted p c F ↔ (s ∈ F ∧ ¬ moves p c F s) ∨
      ∃ t ∈ F, moves p c F t ∧ exchange p c t = s := by
  classical
  simp only [shifted, mem_union, mem_filter, mem_image]
  constructor
  · rintro (h | ⟨t, ⟨ht, hm⟩, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, hm, he⟩
  · rintro (h | ⟨t, ht, hm, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, ⟨ht, hm⟩, he⟩

private theorem exchange_meets_old {p c : ℕ} {F : Finset (Finset ℕ)} {s t : Finset ℕ}
    (hinter : ∀ s ∈ F, ∀ t ∈ F, Meets s t)
    (hs : s ∈ F) (hm : moves p c F s) (ht : t ∈ F) (hn : ¬ moves p c F t) :
    Meets (exchange p c s) t := by
  by_cases hct : c ∈ t
  · exact ⟨c, mem_insert_self _ _, hct⟩
  by_cases hpt : p ∈ t
  · have ht' : exchange p c t ∈ F := by
      by_contra he
      exact hn ⟨hpt, hct, he⟩
    obtain ⟨a, has, hat⟩ := hinter s hs _ ht'
    have hac : a ≠ c := fun h ↦ hm.2.1 (h ▸ has)
    obtain ⟨hap, hat'⟩ := mem_erase.mp ((mem_insert.mp hat).resolve_left hac)
    exact ⟨a, mem_insert_of_mem (mem_erase.mpr ⟨hap, has⟩), hat'⟩
  · obtain ⟨a, has, hat⟩ := hinter s hs t ht
    exact ⟨a, mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hpt (h ▸ hat), has⟩), hat⟩

private theorem shifted_admissible {Q D : Finset ℕ} {p c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible Q D F) (hc : c ∈ D) (hm : p ∈ Q → c ∈ Q) :
    Admissible Q D (shifted p c F) := by
  constructor
  · intro s hs
    rcases mem_shifted.mp hs with hs | ⟨t, ht, _, rfl⟩
    · exact hF.1 s hs.1
    · obtain ⟨htD, a, hat, haQ⟩ := hF.1 t ht
      refine ⟨insert_subset hc (erase_subset _ _ |>.trans htD), ?_⟩
      by_cases ha : a = p
      · exact ⟨c, mem_insert_self _ _, hm (ha ▸ haQ)⟩
      · exact ⟨a, mem_insert_of_mem (mem_erase.mpr ⟨ha, hat⟩), haQ⟩
  · intro s hs t ht
    rcases mem_shifted.mp hs with ⟨hs, hss⟩ | ⟨u, hu, hmu, rfl⟩ <;>
      rcases mem_shifted.mp ht with ⟨ht, htt⟩ | ⟨v, hv, hmv, rfl⟩
    · exact hF.2 s hs t ht
    · exact (exchange_meets_old hF.2 hv hmv hs hss).symm
    · exact exchange_meets_old hF.2 hu hmu ht htt
    · exact ⟨c, mem_insert_self _ _, mem_insert_self _ _⟩

private noncomputable def shiftImage (p c : ℕ) (F : Finset (Finset ℕ)) (s : Finset ℕ) :
    Finset ℕ := by
  classical
  exact if moves p c F s then exchange p c s else s

private theorem shiftImage_eq (p c : ℕ) (F : Finset (Finset ℕ)) :
    F.image (shiftImage p c F) = shifted p c F := by
  classical
  ext s
  rw [mem_image, mem_shifted]
  constructor
  · rintro ⟨t, ht, het⟩
    by_cases hm : moves p c F t
    · exact Or.inr ⟨t, ht, hm, by simpa [shiftImage, hm] using het⟩
    · have he : t = s := by simpa [shiftImage, hm] using het
      exact Or.inl ⟨he ▸ ht, he ▸ hm⟩
  · rintro (⟨hs, hm⟩ | ⟨t, ht, hm, rfl⟩)
    · exact ⟨s, hs, by simp [shiftImage, hm]⟩
    · exact ⟨t, ht, by simp [shiftImage, hm]⟩

private theorem shiftImage_injOn (p c : ℕ) (hpc : p ≠ c) (F : Finset (Finset ℕ)) :
    Set.InjOn (shiftImage p c F) F := by
  classical
  intro s hs t ht hst
  by_cases hms : moves p c F s <;> by_cases hmt : moves p c F t <;>
    simp only [shiftImage, hms, hmt, ite_true, ite_false] at hst
  · have h := congrArg (exchange c p) hst
    simpa only [exchange_back hms.1 hms.2.1 hpc, exchange_back hmt.1 hmt.2.1 hpc] using h
  · exact (hms.2.2 (hst.symm ▸ ht)).elim
  · exact (hmt.2.2 (hst ▸ hs)).elim
  · exact hst

private def supportSum (F : Finset (Finset ℕ)) : ℕ := ∑ s ∈ F, ∑ q ∈ s, q

private theorem supportSum_shifted_lt {p c : ℕ} {F : Finset (Finset ℕ)}
    (hcp : c < p) (hex : ∃ s ∈ F, moves p c F s) :
    supportSum (shifted p c F) < supportSum F := by
  classical
  unfold supportSum
  rw [← shiftImage_eq, sum_image (shiftImage_injOn p c hcp.ne' F)]
  have hlt : ∀ s, moves p c F s → (∑ q ∈ shiftImage p c F s, q) < ∑ q ∈ s, q := by
    intro s hm
    have hc : c ∉ s.erase p := fun h ↦ hm.2.1 (mem_of_mem_erase h)
    rw [show shiftImage p c F s = exchange p c s by simp [shiftImage, hm],
      exchange, sum_insert hc, ← sum_erase_add _ _ hm.1]
    omega
  apply sum_lt_sum
  · intro s _
    by_cases hm : moves p c F s
    · exact (hlt s hm).le
    · simp [shiftImage, hm]
  · obtain ⟨s, hs, hm⟩ := hex
    exact ⟨s, hs, hlt s hm⟩

open Nat in
private def exchangePower (p c x : ℕ) : ℕ := c ^ x.factorization p * ordCompl[p] x

open Nat in
private theorem exchangePower_support {p c x : ℕ} (hp : p.Prime) (hc : c.Prime)
    (hx : x ≠ 0) (hd : p ∣ x) :
    (exchangePower p c x).primeFactors = exchange p c x.primeFactors := by
  have hpos := ordCompl_pos p hx
  have hk : x.factorization p ≠ 0 := by
    have h := (Nat.Prime.dvd_iff_one_le_factorization hp hx).mp hd
    omega
  have hrest : (ordCompl[p] x).primeFactors = x.primeFactors.erase p := by
    have h := congrArg Nat.primeFactors (ordProj_mul_ordCompl_eq_self x p)
    change (p ^ x.factorization p * ordCompl[p] x).primeFactors = x.primeFactors at h
    rw [primeFactors_mul (pow_ne_zero _ hp.ne_zero) hpos.ne', primeFactors_prime_pow hk hp] at h
    have hnp : p ∉ (ordCompl[p] x).primeFactors :=
      fun hp' ↦ not_dvd_ordCompl hp hx (dvd_of_mem_primeFactors hp')
    rw [← h, singleton_union, erase_insert hnp]
  rw [exchangePower, primeFactors_mul (pow_ne_zero _ hc.ne_zero) hpos.ne',
    primeFactors_prime_pow hk hc, hrest, exchange, singleton_union]

open Nat in
private theorem exchangePower_back {p c x : ℕ} (_hp : p.Prime) (hc : c.Prime)
    (hx : x ≠ 0) (hcx : ¬ c ∣ x) : exchangePower c p (exchangePower p c x) = x := by
  let r := ordCompl[p] x
  have hr : r ≠ 0 := (ordCompl_pos p hx).ne'
  have hcr : ¬ c ∣ r := fun h ↦ hcx (h.trans (ordCompl_dvd x p))
  have hfac : (c ^ x.factorization p * r).factorization c = x.factorization p := by
    rw [factorization_mul (pow_ne_zero _ hc.ne_zero) hr, Finsupp.add_apply,
      hc.factorization_pow, Finsupp.single_eq_same, factorization_eq_zero_of_not_dvd hcr, add_zero]
  have hcompl := ordCompl_pow_mul_of_not_dvd (x.factorization p) hc hcr
  rw [exchangePower, exchangePower]
  change p ^ (c ^ x.factorization p * r).factorization c *
    ordCompl[c] (c ^ x.factorization p * r) = x
  rw [hcompl, hfac]
  exact ordProj_mul_ordCompl_eq_self x p

open Nat in
private theorem exchangePower_lt {p c x : ℕ} (hp : p.Prime) (hcp : c < p) (hx : x ≠ 0)
    (hd : p ∣ x) : exchangePower p c x < x := by
  have hpos := ordCompl_pos p hx
  have hk : 0 < x.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hp hx).mp hd
  have hpow : c ^ x.factorization p < p ^ x.factorization p := Nat.pow_lt_pow_left hcp hk.ne'
  calc
    exchangePower p c x < p ^ x.factorization p * ordCompl[p] x :=
      Nat.mul_lt_mul_of_pos_right hpow hpos
    _ = x := ordProj_mul_ordCompl_eq_self x p

private theorem trace_exchangePower {D : Finset ℕ} {p c x : ℕ} (hp : p.Prime) (hc : c.Prime)
    (hcD : c ∈ D) (hx : x ≠ 0) (hd : p ∣ x) :
    trace D (exchangePower p c x) = exchange p c (trace D x) := by
  ext a
  simp only [trace, exchangePower_support hp hc hx hd, exchange, mem_inter, mem_insert, mem_erase]
  by_cases h : a = c
  · subst a
    simp [hcD]
  · simp [h, and_assoc]

private noncomputable def shiftNat (p c : ℕ) (D : Finset ℕ) (F : Finset (Finset ℕ))
    (x : ℕ) : ℕ := by
  classical
  exact if moves p c F (trace D x) then exchangePower p c x else x

private theorem shifted_weight_ge {N p c : ℕ} {D : Finset ℕ} {F : Finset (Finset ℕ)}
    (hp : p.Prime) (hc : c.Prime) (hcp : c < p) (hcD : c ∈ D) :
    weight N D F ≤ weight N D (shifted p c F) := by
  classical
  have htrace : ∀ x, x ∈ Icc 1 N →
      trace D (shiftNat p c D F x) = shiftImage p c F (trace D x) := by
    intro x hx
    have hx0 : x ≠ 0 := by have := (mem_Icc.mp hx).1; omega
    by_cases hm : moves p c F (trace D x)
    · have hpx := Nat.dvd_of_mem_primeFactors (mem_inter.mp hm.1).1
      simpa [shiftNat, shiftImage, hm] using trace_exchangePower hp hc hcD hx0 hpx
    · simp [shiftNat, shiftImage, hm]
  refine card_le_card_of_injOn (shiftNat p c D F) ?_ ?_
  · intro x hx
    have ⟨hxI, hxF⟩ := mem_counted.mp hx
    have ht : shiftImage p c F (trace D x) ∈ shifted p c F :=
      shiftImage_eq p c F ▸ mem_image_of_mem _ hxF
    refine mem_counted.mpr ⟨?_, htrace x hxI ▸ ht⟩
    by_cases hm : moves p c F (trace D x)
    · have hx0 : x ≠ 0 := by have := (mem_Icc.mp hxI).1; omega
      have hpx := Nat.dvd_of_mem_primeFactors (mem_inter.mp hm.1).1
      have hypos : 0 < exchangePower p c x :=
        Nat.mul_pos (pow_pos hc.pos _) (Nat.ordCompl_pos _ hx0)
      have hylt := exchangePower_lt hp hcp hx0 hpx
      have hyI : exchangePower p c x ∈ Icc 1 N :=
        mem_Icc.mpr ⟨hypos, hylt.le.trans (mem_Icc.mp hxI).2⟩
      simpa [shiftNat, hm] using hyI
    · simpa [shiftNat, hm] using hxI
  · intro x hx y hy hxy
    have ⟨hxI, hxF⟩ := mem_counted.mp hx
    have ⟨hyI, hyF⟩ := mem_counted.mp hy
    have he : trace D x = trace D y := shiftImage_injOn p c hcp.ne' F hxF hyF
      ((htrace x hxI).symm.trans ((congrArg (trace D) hxy).trans (htrace y hyI)))
    by_cases hm : moves p c F (trace D x)
    · have hm' : moves p c F (trace D y) := he ▸ hm
      have hxx : x ≠ 0 := by have := (mem_Icc.mp hxI).1; omega
      have hyy : y ≠ 0 := by have := (mem_Icc.mp hyI).1; omega
      have hcx : ¬ c ∣ x := fun h ↦ hm.2.1 (mem_inter.mpr ⟨hc.mem_primeFactors h hxx, hcD⟩)
      have hcy : ¬ c ∣ y := fun h ↦ hm'.2.1 (mem_inter.mpr ⟨hc.mem_primeFactors h hyy, hcD⟩)
      have hpow : exchangePower p c x = exchangePower p c y := by
        simpa [shiftNat, hm, hm'] using hxy
      simpa only [exchangePower_back hp hc hxx hcx, exchangePower_back hp hc hyy hcy] using
        congrArg (exchangePower c p) hpow
    · have hm' : ¬ moves p c F (trace D y) := he ▸ hm
      simpa [shiftNat, hm, hm'] using hxy

private theorem exists_optimal_left_closed (N : ℕ) (Q D : Finset ℕ) :
    ∃ F, Optimal N Q D F ∧ SupportUpward D F ∧
      ∀ p c, p.Prime → c.Prime → c ∈ D → c < p → (p ∈ Q → c ∈ Q) → LeftClosed p c F := by
  classical
  obtain ⟨O, hO⟩ := exists_optimal N Q D
  let H := (admissibleFamilies Q D).filter fun F ↦ weight N D F = weight N D O
  have hHO : O ∈ H := mem_filter.mpr ⟨mem_admissibleFamilies.mpr hO.1, rfl⟩
  obtain ⟨P, hP, hPmax⟩ := H.exists_max_image Finset.card ⟨O, hHO⟩
  let M := H.filter fun F ↦ F.card = P.card
  have hMP : P ∈ M := mem_filter.mpr ⟨hP, rfl⟩
  obtain ⟨F, hF, hFmin⟩ := M.exists_min_image supportSum ⟨P, hMP⟩
  have hFH : F ∈ H := (mem_filter.mp hF).1
  have hFP : F.card = P.card := (mem_filter.mp hF).2
  have hFw : weight N D F = weight N D O := (mem_filter.mp hFH).2
  have hFad := mem_admissibleFamilies.mp (mem_filter.mp hFH).1
  have hopt : Optimal N Q D F := ⟨hFad, fun G hG ↦ hFw ▸ hO.2 G hG⟩
  have hH : ∀ G, Admissible Q D G → weight N D F ≤ weight N D G → G ∈ H := by
    intro G hG hGe
    exact mem_filter.mpr ⟨mem_admissibleFamilies.mpr hG, (le_antisymm (hopt.2 G hG) hGe).trans hFw⟩
  refine ⟨F, hopt, ?_, ?_⟩
  · have hs := subset_upClosure (fun s hs ↦ (hFad.1 s hs).1)
    have hU := hH _ hFad.upClosure (weight_mono hs)
    exact upward_of_upClosure_eq (eq_of_subset_of_card_le hs (by simpa [hFP] using hPmax _ hU)).symm
  · intro p c hp hc hcD hcp hQ s hs hpS hcS
    by_contra hno
    have hms : moves p c F s := ⟨hpS, hcS, hno⟩
    let G := shifted p c F
    have hGh := hH G (shifted_admissible hFad hcD hQ) (shifted_weight_ge hp hc hcp hcD)
    have hcard : G.card = F.card := by
      dsimp [G]
      rw [← shiftImage_eq, card_image_iff]
      exact shiftImage_injOn p c hcp.ne' F
    have hGM : G ∈ M := mem_filter.mpr ⟨hGh, hcard.trans hFP⟩
    exact (supportSum_shifted_lt hcp ⟨s, hs, hms⟩).not_ge (hFmin G hGM)

/-! ### The two cutoff arguments -/

private def smallPrimes (k : ℕ) : Finset ℕ := (Icc 2 k).filter Nat.Prime

private def outsideBase (N k : ℕ) : Finset ℕ := N.primeFactors ∪ smallPrimes k

private def insideBase (N k : ℕ) : Finset ℕ := insert 2 (N.primeFactors.filter (· ≤ k))

private theorem outsideBase_two (N : ℕ) : outsideBase N 2 = insert 2 N.primeFactors := by
  ext p
  by_cases hp : p = 2
  · subst p
    simp [outsideBase, smallPrimes, Nat.prime_two]
  · simp [outsideBase, smallPrimes, hp, or_comm]

private theorem insideBase_bound (N : ℕ) : insideBase N N = insert 2 N.primeFactors := by
  unfold insideBase
  congr 1
  exact filter_eq_self.mpr fun _ hp ↦ Nat.le_of_mem_primeFactors hp

private theorem outsideBase_step {N k : ℕ} (hk : 2 < k) :
    outsideBase N k = if k.Prime then insert k (outsideBase N (k - 1))
      else outsideBase N (k - 1) := by
  ext p
  by_cases hpp : p = k
  · subst p
    by_cases h : k.Prime <;> simp [outsideBase, smallPrimes, hk.le, h]
  · have he : p ≤ k ↔ p ≤ k - 1 := by omega
    by_cases h : k.Prime <;> simp [outsideBase, smallPrimes, h, hpp, he]

private theorem insideBase_step {N k : ℕ} (hk : 0 < k) :
    insideBase N k = if k ∈ N.primeFactors then insert k (insideBase N (k - 1))
      else insideBase N (k - 1) := by
  ext p
  by_cases hpp : p = k
  · subst p
    by_cases h : k ∈ N.primeFactors <;> simp [insideBase, h]
  · have he : p ≤ k ↔ p ≤ k - 1 := by omega
    by_cases h : k ∈ N.primeFactors <;> simp [insideBase, h, hpp, he]

private theorem prune_outside {N : ℕ}
    (hcount : ∀ p, p.Prime → 2 < p → p ∉ N.primeFactors →
      ∀ s ⊆ outsideBase N (p - 1),
        2 * (highSlice (outsideBase N (p - 1)) s N p).card ≤
          (Slice (outsideBase N (p - 1)) s N).card)
    (k : ℕ) (hk : 2 ≤ k) {F : Finset (Finset ℕ)}
    (hF : Admissible N.primeFactors (outsideBase N k) F) :
    ∃ G, Admissible N.primeFactors (insert 2 N.primeFactors) G ∧
      weight N (outsideBase N k) F ≤ weight N (insert 2 N.primeFactors) G := by
  induction k using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hk₂ : k = 2
    · subst k
      rw [outsideBase_two] at hF ⊢
      exact ⟨F, hF, le_rfl⟩
    have hk' : 2 < k := by omega
    let D := outsideBase N (k - 1)
    have hj : k - 1 < k := by omega
    have hj₂ : 2 ≤ k - 1 := by omega
    obtain hpk | hpk := em k.Prime
    · have hD : outsideBase N k = insert k D := by simp [outsideBase_step hk', hpk, D]
      by_cases hq : k ∈ N.primeFactors
      · have hkD : k ∈ D := mem_union_left _ hq
        rw [hD, insert_eq_of_mem hkD] at hF ⊢
        exact ih (k - 1) hj hj₂ hF
      · have hkD : k ∉ D := by simp [D, outsideBase, smallPrimes, hq]; omega
        have h2D : 2 ∈ D := mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hj₂⟩,
          Nat.prime_two⟩)
        obtain ⟨P, hP, hu, hl⟩ := exists_optimal_left_closed N N.primeFactors (insert k D)
        have hleft := hl k 2 hpk Nat.prime_two (mem_insert_of_mem h2D) hk'
          (fun hkQ ↦ (hq hkQ).elim)
        have hmeet : ∀ s ∈ critical D P k, Meets s N.primeFactors := by
          intro s hs
          obtain ⟨a, has, haQ⟩ := (hP.1.1 _ (mem_critical.mp hs).2.2).2
          have hap : a ≠ k := fun h ↦ hq (h ▸ haQ)
          exact ⟨a, (mem_insert.mp has).resolve_left hap, haQ⟩
        obtain ⟨R, hRad, hR⟩ := exists_drop_coordinate hpk hkD h2D hP.1 hu hleft hmeet
          (fun s hs ↦ hcount k hpk hk' hq s (mem_critical.mp hs).1)
        obtain ⟨G, hG, hle⟩ := ih (k - 1) hj hj₂ hRad
        rw [hD] at hF ⊢
        exact ⟨G, hG, (hP.2 F hF).trans (hR.trans hle)⟩
    · have hD : outsideBase N k = D := by simp [outsideBase_step hk', hpk, D]
      rw [hD] at hF ⊢
      exact ih (k - 1) hj hj₂ hF

private theorem counted_subset_comparator {N q : ℕ} {F : Finset (Finset ℕ)}
    (hN : 2 ∉ N.primeFactors) (hF : Admissible N.primeFactors
      (insideBase N q) F) (hpairs : ∀ p ∈ N.primeFactors, p ≤ q → ({2, p} : Finset ℕ) ∈ F) :
    counted N (insideBase N q) F ⊆ ahlswedeKhachatrianSet N q := by
  intro x hx
  obtain ⟨hxI, hxF⟩ := mem_counted.mp hx
  have hxD : trace (insideBase N q) x ⊆ insideBase N q := trace_subset _ _
  have hx0 : x ≠ 0 := by have := (mem_Icc.mp hxI).1; omega
  refine mem_filter.mpr ⟨hxI, ?_⟩
  by_cases h2 : 2 ∈ trace (insideBase N q) x
  · obtain ⟨p, hps, hpQ⟩ := (hF.1 _ hxF).2
    have hne : p ≠ 2 := fun he ↦ hN (he ▸ hpQ)
    have hpF : p ∈ N.primeFactors.filter (· ≤ q) :=
      (mem_insert.mp (hxD hps)).resolve_left hne
    exact Or.inr ⟨p, hpF, Nat.Prime.dvd_mul_of_dvd_ne hne.symm Nat.prime_two
      (Nat.prime_of_mem_primeFactors hpQ) (Nat.dvd_of_mem_primeFactors (mem_inter.mp h2).1)
      (Nat.dvd_of_mem_primeFactors (mem_inter.mp hps).1)⟩
  · apply Or.inl
    refine (prod_dvd_prod_of_subset _ _ _ ?_).trans x.prod_primeFactors_dvd
    intro p hp
    obtain ⟨hpQ, hpq⟩ := mem_filter.mp hp
    obtain ⟨r, hr, hrp⟩ := hF.2 _ hxF _ (hpairs p hpQ hpq)
    rcases mem_insert.mp hrp with he | he
    · exact (h2 (he ▸ hr)).elim
    · have he' := mem_singleton.mp he
      exact he' ▸ (mem_inter.mp hr).1

private theorem prune_inside {N : ℕ} (hodd : 2 ∉ N.primeFactors)
    (hcount : ∀ p ∈ N.primeFactors, ∀ s ⊆ insideBase N (p - 1),
      2 * (highSlice (insideBase N (p - 1)) s N p).card ≤
        (Slice (insideBase N (p - 1)) s N).card)
    (k : ℕ) {F : Finset (Finset ℕ)} (hF : Admissible N.primeFactors (insideBase N k) F)
    (hpos : 0 < weight N (insideBase N k) F) :
    ∃ q ∈ N.primeFactors, weight N (insideBase N k) F ≤ (ahlswedeKhachatrianSet N q).card := by
  induction k using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      have hxt := (mem_counted.mp hx).2
      obtain ⟨p, hps, hpQ⟩ := (hF.1 _ hxt).2
      have hD := trace_subset (insideBase N 0) x hps
      have hpe : p = 2 := by
        simpa [insideBase, Nat.ne_of_gt (Nat.pos_of_mem_primeFactors hpQ)] using hD
      exact (hodd (hpe ▸ hpQ)).elim
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have hj : k - 1 < k := by omega
    let D := insideBase N (k - 1)
    by_cases hq : k ∈ N.primeFactors
    · have hD : insideBase N k = insert k D := by simp [insideBase_step hk', hq, D]
      have hp := Nat.prime_of_mem_primeFactors hq
      have hk₂ : 2 < k := lt_of_le_of_ne hp.two_le (fun he ↦ hodd (he ▸ hq))
      have hkD : k ∉ D := by simp [D, insideBase, hk₂.ne', hq]; omega
      obtain ⟨P, hP, hu, hl⟩ := exists_optimal_left_closed N N.primeFactors (insideBase N k)
      have hWP := hP.2 F hF
      by_cases hpair : ({2, k} : Finset ℕ) ∈ P
      · refine ⟨k, hq, hWP.trans (card_le_card (counted_subset_comparator hodd hP.1 ?_))⟩
        intro p hpQ hpk
        rcases lt_or_eq_of_le hpk with hlt | rfl
        · have hnp : p ≠ 2 := fun he ↦ hodd (he ▸ hpQ)
          have hpD : p ∈ insideBase N k := mem_insert_of_mem (mem_filter.mpr ⟨hpQ, hpk⟩)
          have hc := hl k p hp (Nat.prime_of_mem_primeFactors hpQ) hpD hlt (fun _ ↦ hpQ)
            _ hpair (by simp) (by simp [hnp, hlt.ne])
          have he : ({2, k} : Finset ℕ).erase k = {2} := by
            rw [pair_comm, erase_insert (by simpa using hk₂.ne')]
          simpa [he, pair_comm] using hc
        · exact hpair
      · have hm : ∀ s ⊆ insideBase N k, ¬ Meets s N.primeFactors → s ⊆ {2} := by
          intro s hs hn p hps
          rcases mem_insert.mp (hs hps) with he | hr
          · exact mem_singleton.mpr he
          · exact (hn ⟨p, hps, (mem_filter.mp hr).1⟩).elim
        have hmeet : ∀ s ∈ critical D P k, Meets s N.primeFactors := by
          intro s hs
          by_contra hn
          have hsi := mem_critical.mp hs
          have hsD : s ⊆ insideBase N k := hsi.1.trans (hD ▸ subset_insert k D)
          have hsub : insert k s ⊆ ({2, k} : Finset ℕ) := by
            simpa [pair_comm] using insert_subset_insert k (hm s hsD hn)
          exact hpair (hu _ hsi.2.2 _ hsub (by simp [insideBase, hq]))
        have hc : ∃ c ∈ N.primeFactors, c < k := by
          by_contra! hn
          obtain ⟨x, hx⟩ := card_pos.mp (hpos.trans_le hWP)
          have hxP := (mem_counted.mp hx).2
          let s := trace (insideBase N k) x
          have hs : s ⊆ ({2, k} : Finset ℕ) := by
            intro p hpS
            rcases mem_insert.mp (trace_subset _ _ hpS) with he | he
            · simp [he]
            · obtain ⟨hmem, hle⟩ := mem_filter.mp he
              have hpe := le_antisymm hle (hn p hmem)
              simp [hpe]
          exact hpair (hu s hxP _ hs (by simp [insideBase, hq]))
        obtain ⟨c, hcQ, hck⟩ := hc
        have hcD : c ∈ D := mem_insert_of_mem (mem_filter.mpr ⟨hcQ, by omega⟩)
        have hleft := hl k c hp (Nat.prime_of_mem_primeFactors hcQ)
          (hD ▸ mem_insert_of_mem hcD) hck (fun _ ↦ hcQ)
        rw [hD] at hP hu
        obtain ⟨G, hG, hle⟩ := exists_drop_coordinate hp hkD hcD hP.1 hu hleft hmeet
          (fun s hs ↦ hcount k hq s (mem_critical.mp hs).1)
        have hle' : weight N (insideBase N k) F ≤ weight N D G := by
          rw [hD] at hWP ⊢
          exact hWP.trans hle
        obtain ⟨q, hqQ, hGq⟩ := ih (k - 1) hj hG (hpos.trans_le hle')
        exact ⟨q, hqQ, hle'.trans hGq⟩
    · have hD : insideBase N k = D := by simp [insideBase_step hk', hq, D]
      rw [hD] at hF hpos ⊢
      exact ih (k - 1) hj hF hpos

private theorem trace_full {N a : ℕ} (ha : a ≤ N) : trace (outsideBase N N) a = a.primeFactors := by
  apply inter_eq_left.mpr
  intro p hp
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primeFactors hp).two_le, (Nat.le_of_mem_primeFactors hp).trans ha⟩,
    Nat.prime_of_mem_primeFactors hp⟩)

private theorem actualFamily_admissible {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : IsPairwiseNonCoprimeWithTop N A) :
    Admissible N.primeFactors (outsideBase N N) (A.image (trace (outsideBase N N))) := by
  constructor
  · rintro _ hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    refine ⟨trace_subset _ _, ?_⟩
    rw [trace_full (mem_top_interval hA ha).2]
    exact support_meets_top hN hA ha
  · intro s hs t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
    rw [trace_full (mem_top_interval hA ha).2, trace_full (mem_top_interval hA hb).2]
    exact supports_intersect hN hA ha hb

private theorem actualFamily_card_le {N : ℕ} {A : Finset ℕ}
    (hA : IsPairwiseNonCoprimeWithTop N A) :
    A.card ≤ weight N (outsideBase N N) (A.image (trace (outsideBase N N))) :=
  card_le_card fun _ ha ↦ mem_counted.mpr ⟨hA.1 ha, mem_image_of_mem _ ha⟩

/-! ### Exact period and parity counts at a prime factor of `N` -/

private theorem trace_congr_dvd {D : Finset ℕ} {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ q ∈ D, (q ∣ x ↔ q ∣ y)) : trace D x = trace D y := by
  ext q
  by_cases hq : q ∈ D
  · simp [trace, hq, Nat.mem_primeFactors_of_ne_zero hx, Nat.mem_primeFactors_of_ne_zero hy, h q hq]
  · simp [trace, hq]

private theorem trace_add_period {D : Finset ℕ} {x k j : ℕ} (hx : 0 < x)
    (hD : ∀ q ∈ D, q ∣ k) : trace D (x + k * j) = trace D x := by
  apply trace_congr_dvd (by omega) hx.ne'
  exact fun q hq ↦ (Nat.dvd_add_iff_left ((hD q hq).trans (dvd_mul_right k j))).symm

private theorem trace_mul_prime {D : Finset ℕ} {x p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hpD : p ∉ D) (hD : ∀ q ∈ D, q.Prime) : trace D (p * x) = trace D x := by
  apply trace_congr_dvd (Nat.mul_pos hp.pos hx).ne' hx.ne'
  intro q hq
  have hnp : ¬ q ∣ p := fun h ↦ hpD (((hp.dvd_iff_eq (hD q hq).ne_one).mp h) ▸ hq)
  exact ⟨fun h ↦ ((hD q hq).dvd_mul.mp h).resolve_left hnp,
    fun h ↦ h.trans (dvd_mul_left x p)⟩

private theorem mem_slice {D s : Finset ℕ} {N x : ℕ} :
    x ∈ Slice D s N ↔ 1 ≤ x ∧ x ≤ N ∧ trace D x = s := by
  simp [Slice, and_assoc]

private theorem card_slice_period {D s : Finset ℕ} {k p : ℕ} (hk : 0 < k)
    (_hp : 0 < p) (hD : ∀ q ∈ D, q ∣ k) :
    (Slice D s (k * p)).card = p * (Slice D s k).card := by
  have h : ((Slice D s k) ×ˢ range p).card = (Slice D s (k * p)).card := by
    apply card_bij (fun (a : ℕ × ℕ) ↦ fun _ ↦ a.1 + k * a.2)
    · rintro ⟨x, j⟩ ha
      obtain ⟨hx, hj⟩ := mem_product.mp ha
      obtain ⟨hx₁, hxk, hxs⟩ := mem_slice.mp hx
      have hjp := mem_range.mp hj
      refine mem_slice.mpr ⟨by omega, ?_, (trace_add_period hx₁ hD).trans hxs⟩
      calc
        x + k * j ≤ k + k * j := Nat.add_le_add_right hxk _
        _ = k * (j + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ k * p := Nat.mul_le_mul_left _ hjp
    · rintro ⟨x, j⟩ h₁ ⟨y, i⟩ h₂ he
      change x + k * j = y + k * i at he
      obtain ⟨hx, _⟩ := mem_product.mp h₁
      obtain ⟨hy, _⟩ := mem_product.mp h₂
      obtain ⟨hx₁, hxk, _⟩ := mem_slice.mp hx
      obtain ⟨hy₁, hyk, _⟩ := mem_slice.mp hy
      have hlim : ∀ a b r t : ℕ, a ≤ k → 0 < b → r < t → a + k * r < b + k * t := by
        intro a b r t ha hb hrt
        have hm := Nat.mul_le_mul_left k (show r + 1 ≤ t by omega)
        rw [Nat.mul_succ] at hm
        omega
      have hji : j = i := by
        rcases lt_trichotomy j i with hlt | heq | hgt
        · exact ((hlim x y j i hxk hy₁ hlt).ne he).elim
        · exact heq
        · exact ((hlim y x i j hyk hx₁ hgt).ne he.symm).elim
      subst i
      have hxy : x = y := by omega
      simp [hxy]
    · intro z hz
      obtain ⟨hz₁, hzN, hzs⟩ := mem_slice.mp hz
      let r := (z - 1) % k + 1
      let j := (z - 1) / k
      have he : r + k * j = z := by
        have hm := Nat.mod_add_div (z - 1) k
        dsimp [r, j]
        omega
      have hr₁ : 1 ≤ r := by dsimp [r]; omega
      have hrk : r ≤ k := Nat.succ_le_of_lt (Nat.mod_lt _ hk)
      have hj : j < p := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; omega)
      have hrs : trace D r = s := by
        rw [← trace_add_period (j := j) hr₁ hD, he]
        exact hzs
      exact ⟨(r, j), mem_product.mpr ⟨mem_slice.mpr ⟨hr₁, hrk, hrs⟩, mem_range.mpr hj⟩, he⟩
  simpa [card_product, Nat.mul_comm] using h.symm

private theorem card_highSlice_mul {D s : Finset ℕ} {k p : ℕ} (hp : p.Prime)
    (hpD : p ∉ D) (hD : ∀ q ∈ D, q.Prime) :
    (highSlice D s (k * p) p).card = (Slice D s k).card := by
  symm
  apply card_bij (fun x _ ↦ p * x)
  · intro x hx
    obtain ⟨hx₁, hxk, hxs⟩ := mem_slice.mp hx
    refine mem_filter.mpr ⟨mem_slice.mpr ⟨Nat.mul_pos hp.pos hx₁, ?_,
      (trace_mul_prime hx₁ hp hpD hD).trans hxs⟩, dvd_mul_right p x⟩
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hxk
  · intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro y hy
    obtain ⟨hyS, hdy⟩ := mem_filter.mp hy
    obtain ⟨hy₁, hyN, hys⟩ := mem_slice.mp hyS
    obtain ⟨x, rfl⟩ := hdy
    have hx₁ : 0 < x := Nat.pos_of_mul_pos_left hy₁
    have hxk : x ≤ k := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hyN) hp.pos
    exact ⟨x, mem_slice.mpr ⟨hx₁, hxk, (trace_mul_prime hx₁ hp hpD hD).symm.trans hys⟩, rfl⟩

private theorem parity_balance {N : ℕ} {S : Finset ℕ} (hodd : ¬ 2 ∣ N)
    (hS : S ⊆ Icc 1 N)
    (hreflect : ∀ x, 1 ≤ x → x < N → (x ∈ S ↔ N - x ∈ S)) :
    (2 * (S.filter (2 ∣ ·)).card + (if N ∈ S then 1 else 0) = S.card) ∧
    (2 * (S.filter (fun x ↦ ¬ 2 ∣ x)).card = S.card + (if N ∈ S then 1 else 0)) := by
  let E := S.filter (2 ∣ ·)
  let O := S.filter (fun x ↦ ¬ 2 ∣ x)
  have hN' : N ∉ E := fun h ↦ hodd (mem_filter.mp h).2
  have hsum : E.card + O.card = S.card := card_filter_add_card_filter_not _
  have hpar : ∀ x, x ≤ N → (2 ∣ (N - x) ↔ ¬ 2 ∣ x) := by
    intro x hx
    simp only [Nat.dvd_iff_mod_eq_zero] at hodd ⊢
    omega
  have hcard : E.card = (O.erase N).card := by
    apply card_bij (fun x _ ↦ N - x)
    · intro x hx
      obtain ⟨hxS, hx2⟩ := mem_filter.mp hx
      obtain ⟨hx₁, hxN⟩ := mem_Icc.mp (hS hxS)
      have hxlt : x < N := lt_of_le_of_ne hxN (fun h ↦ hN' (h ▸ hx))
      exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨(hreflect x hx₁ hxlt).mp hxS,
        fun hd ↦ (hpar x hxN).mp hd hx2⟩⟩
    · intro x hx y hy he
      have hxN := (mem_Icc.mp (hS (mem_filter.mp hx).1)).2
      have hyN := (mem_Icc.mp (hS (mem_filter.mp hy).1)).2
      omega
    · intro y hy
      obtain ⟨hyne, hyO⟩ := mem_erase.mp hy
      obtain ⟨hyS, hy2⟩ := mem_filter.mp hyO
      obtain ⟨hy₁, hyN⟩ := mem_Icc.mp (hS hyS)
      refine ⟨N - y, mem_filter.mpr ⟨(hreflect y hy₁ (lt_of_le_of_ne hyN hyne)).mp hyS,
        (hpar y hyN).mpr hy2⟩, by omega⟩
  by_cases htop : N ∈ S
  · have htopO : N ∈ O := mem_filter.mpr ⟨htop, hodd⟩
    have he := card_erase_add_one htopO
    simp only [htop, ite_true]
    change 2 * E.card + 1 = S.card ∧ 2 * O.card = S.card + 1
    omega
  · have htopO : N ∉ O := fun h ↦ htop (mem_filter.mp h).1
    rw [erase_eq_of_notMem htopO] at hcard
    simp only [htop, ite_false]
    change 2 * E.card + 0 = S.card ∧ 2 * O.card = S.card + 0
    omega

private theorem trace_reflect {N x : ℕ} {D : Finset ℕ} (hx : 1 ≤ x) (hxN : x < N)
    (hD : ∀ q ∈ D, q ∣ N) : trace D (N - x) = trace D x := by
  apply trace_congr_dvd (by omega) (by omega)
  exact fun q hq ↦ Nat.dvd_sub_iff_right hxN.le (hD q hq)

private theorem slice_parity {N x : ℕ} {D s : Finset ℕ} (hD : 2 ∉ D)
    (hs : s ⊆ insert 2 D) : x ∈ Slice (insert 2 D) s N ↔
      x ∈ Slice D (s.erase 2) N ∧ ((2 ∣ x) ↔ 2 ∈ s) := by
  simp only [mem_slice]
  by_cases hx₁ : 1 ≤ x
  · have hx0 : x ≠ 0 := by omega
    rw [trace_insert Nat.prime_two hx0]
    have htr : 2 ∉ trace D x := notMem_trace_of_notMem hD
    by_cases hx₂ : 2 ∣ x
    · simp only [hx₁, hx₂, true_and, ite_true, true_iff]
      constructor
      · rintro ⟨hxN, rfl⟩
        exact ⟨⟨hxN, (erase_insert htr).symm⟩, mem_insert_self _ _⟩
      · rintro ⟨⟨hxN, he⟩, h₂⟩
        exact ⟨hxN, he ▸ insert_erase h₂⟩
    · simp only [hx₁, hx₂, true_and, ite_false, false_iff]
      constructor
      · rintro ⟨hxN, rfl⟩
        exact ⟨⟨hxN, (erase_eq_of_notMem htr).symm⟩, htr⟩
      · rintro ⟨⟨hxN, he⟩, h₂⟩
        exact ⟨hxN, he.trans (erase_eq_of_notMem h₂)⟩
  · simp [hx₁]

private theorem inside_slice_doubles {N p : ℕ} (hN : 2 ≤ N) (hodd : 2 ∉ N.primeFactors)
    (hpQ : p ∈ N.primeFactors) (s : Finset ℕ) (hs : s ⊆ insideBase N (p - 1)) :
    2 * (highSlice (insideBase N (p - 1)) s N p).card ≤
      (Slice (insideBase N (p - 1)) s N).card := by
  let D := N.primeFactors.filter (· ≤ p - 1)
  let S := Slice D (s.erase 2) N
  let H := highSlice D (s.erase 2) N p
  have hp := Nat.prime_of_mem_primeFactors hpQ
  have hp₃ : 3 ≤ p := by
    have hnp : p ≠ 2 := fun he ↦ hodd (he ▸ hpQ)
    have := hp.two_le
    omega
  have hpd := Nat.dvd_of_mem_primeFactors hpQ
  obtain ⟨k, hkN⟩ := hpd
  have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p * k)
  have hpk : p ∉ D := by simp [D, hpQ]; omega
  have hDprime : ∀ q ∈ D, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have hD : ∀ q ∈ D, q ∣ N := fun q hq ↦ Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1
  have hDk : ∀ q ∈ D, q ∣ k := by
    intro q hq
    have hqp : q ≠ p := fun h ↦ hpk (h ▸ hq)
    have hqN : q ∣ p * k := hkN ▸ hD q hq
    exact ((hDprime q hq).dvd_mul.mp hqN).resolve_left
      (fun h ↦ hqp (((hp.dvd_iff_eq (hDprime q hq).ne_one).mp h).symm))
  have hcard : S.card = p * H.card := by
    dsimp [S, H]
    rw [hkN, Nat.mul_comm p k, card_slice_period hk hp.pos hDk, card_highSlice_mul hp hpk hDprime]
  have hodd' : ¬ 2 ∣ N := fun h ↦ hodd (Nat.prime_two.mem_primeFactors h (by omega))
  have hS : S ⊆ Icc 1 N := filter_subset _ _
  have hH : H ⊆ Icc 1 N := (filter_subset _ _).trans hS
  have hrs : ∀ x, 1 ≤ x → x < N → (x ∈ S ↔ N - x ∈ S) := by
    intro x hx hxN
    simp [S, mem_slice, hx, hxN.le, show 1 ≤ N - x by omega, show N - x ≤ N by omega,
      trace_reflect hx hxN hD]
  have hrh : ∀ x, 1 ≤ x → x < N → (x ∈ H ↔ N - x ∈ H) := by
    intro x hx hxN
    have hdiv : p ∣ N := ⟨k, hkN⟩
    simp only [H, highSlice, mem_filter]
    change x ∈ S ∧ p ∣ x ↔ N - x ∈ S ∧ p ∣ N - x
    exact and_congr (hrs x hx hxN) (Nat.dvd_sub_iff_right hxN.le hdiv).symm
  have hsbal := parity_balance hodd' hS hrs
  have hhbal := parity_balance hodd' hH hrh
  have hcard₃ : 3 * H.card ≤ S.card := hcard ▸ Nat.mul_le_mul_right H.card hp₃
  have htop : N ∈ H ↔ N ∈ S := by simp [H, highSlice, show p ∣ N from ⟨k, hkN⟩, S]
  have hmark : (if N ∈ H then 1 else 0 : ℕ) = (if N ∈ S then 1 else 0) := by
    by_cases h : N ∈ S
    · simp [h, htop.mpr h]
    · have hh : N ∉ H := fun hh ↦ h (htop.mp hh)
      simp [h, hh]
  have hnotD : 2 ∉ D := fun h ↦ hodd (mem_filter.mp h).1
  by_cases h₂ : 2 ∈ s
  · have heS : Slice (insideBase N (p - 1)) s N = S.filter (2 ∣ ·) := by
      ext x
      simpa [insideBase, S, D, h₂] using (slice_parity (x := x) hnotD hs)
    have heH : highSlice (insideBase N (p - 1)) s N p = H.filter (2 ∣ ·) := by
      ext x
      simp only [highSlice, heS, H, mem_filter]
      tauto
    rw [heS, heH]
    rw [hmark] at hhbal
    omega
  · have heS : Slice (insideBase N (p - 1)) s N = S.filter (fun x ↦ ¬ 2 ∣ x) := by
      ext x
      simpa [insideBase, S, D, h₂] using (slice_parity (x := x) hnotD hs)
    have heH : highSlice (insideBase N (p - 1)) s N p = H.filter (fun x ↦ ¬ 2 ∣ x) := by
      ext x
      simp only [highSlice, heS, H, mem_filter]
      tauto
    rw [heS, heH]
    rw [hmark] at hhbal
    have he : (if N ∈ S then 1 else 0) ≤ H.card := by
      split
      · exact card_pos.mpr ⟨N, htop.mpr ‹N ∈ S›⟩
      · exact Nat.zero_le _
    omega

/-! ### Sifted intervals and their slice weights -/

private def sifted (T : Finset ℕ) (B : ℕ) : Finset ℕ :=
  (Icc 1 B).filter fun a ↦ Disjoint a.primeFactors T

private abbrev siftCount (T : Finset ℕ) (N b : ℕ) : ℕ := (sifted T (N / b)).card

private theorem mem_sifted_dvd {T : Finset ℕ} {B x : ℕ}
    (hT : ∀ q ∈ T, q.Prime) : x ∈ sifted T B ↔
      1 ≤ x ∧ x ≤ B ∧ ∀ q ∈ T, ¬ q ∣ x := by
  simp only [sifted, mem_filter, mem_Icc, disjoint_left]
  constructor
  · rintro ⟨⟨hx, hxB⟩, h⟩
    exact ⟨hx, hxB, fun q hq hqx ↦ h (a := q) ((hT q hq).mem_primeFactors hqx (by omega)) hq⟩
  · rintro ⟨hx, hxB, h⟩
    exact ⟨⟨hx, hxB⟩, fun _ hqx hq ↦ h _ hq (Nat.dvd_of_mem_primeFactors hqx)⟩

private def supportProduct (s : Finset ℕ) : ℕ := ∏ q ∈ s, q

private theorem supportProduct_pos {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) :
    0 < supportProduct s := prod_pos fun q hq ↦ (hs q hq).pos

private theorem supportProduct_dvd {s : Finset ℕ} {x : ℕ} (hs : s ⊆ x.primeFactors) :
    supportProduct s ∣ x := (prod_dvd_prod_of_subset _ _ _ hs).trans x.prod_primeFactors_dvd

private theorem trace_mul_support {D s : Finset ℕ} {x : ℕ} (hD : ∀ q ∈ D, q.Prime)
    (hs : s ⊆ D) (hx : 0 < x) :
    trace D (supportProduct s * x) = s ↔ ∀ q ∈ D \ s, ¬ q ∣ x := by
  have hsp : ∀ q ∈ s, q.Prime := fun q hq ↦ hD q (hs hq)
  have hfac : (supportProduct s).primeFactors = s := Nat.primeFactors_prod hsp
  rw [trace, Nat.primeFactors_mul (supportProduct_pos hsp).ne' hx.ne', hfac]
  constructor
  · intro h q hq hdiv
    have hq' := mem_sdiff.mp hq
    exact hq'.2 (h ▸ mem_inter.mpr ⟨mem_union_right _ ((hD q hq'.1).mem_primeFactors hdiv hx.ne'),
      hq'.1⟩)
  · intro h
    ext q
    constructor
    · intro hq
      obtain ⟨he, hqD⟩ := mem_inter.mp hq
      rcases mem_union.mp he with hqs | hqx
      · exact hqs
      · by_contra hqs
        exact h q (mem_sdiff.mpr ⟨hqD, hqs⟩) (Nat.dvd_of_mem_primeFactors hqx)
    · intro hq
      exact mem_inter.mpr ⟨mem_union_left _ hq, hs hq⟩

private theorem card_slice_eq_sift {N : ℕ} {D s : Finset ℕ} (hD : ∀ q ∈ D, q.Prime)
    (hs : s ⊆ D) : (Slice D s N).card = siftCount (D \ s) N (supportProduct s) := by
  let b := supportProduct s
  have hb := supportProduct_pos fun q hq ↦ hD q (hs hq)
  have ht : ∀ q ∈ D \ s, q.Prime := fun q hq ↦ hD q (mem_sdiff.mp hq).1
  symm
  apply card_bij (fun x _ ↦ b * x)
  · intro x hx
    obtain ⟨hx₁, hxN, hxt⟩ := (mem_sifted_dvd ht).mp hx
    refine mem_slice.mpr ⟨Nat.mul_pos hb hx₁, ?_, (trace_mul_support hD hs hx₁).mpr hxt⟩
    exact Nat.mul_comm x b ▸ (Nat.le_div_iff_mul_le hb).mp hxN
  · intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left hb he
  · intro y hy
    obtain ⟨hy₁, hyN, hys⟩ := mem_slice.mp hy
    have hdiv : b ∣ y := supportProduct_dvd fun q hq ↦ (mem_inter.mp (hys.symm ▸ hq)).1
    obtain ⟨x, rfl⟩ := hdiv
    have hx₁ : 0 < x := Nat.pos_of_mul_pos_left hy₁
    exact ⟨x, (mem_sifted_dvd ht).mpr ⟨hx₁,
      (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hyN),
      (trace_mul_support hD hs hx₁).mp hys⟩, rfl⟩

private theorem card_highSlice_eq_sift {N p : ℕ} {D s : Finset ℕ} (hD : ∀ q ∈ D, q.Prime)
    (hs : s ⊆ D) (hp : p.Prime) (hpD : p ∉ D) :
    (highSlice D s N p).card = siftCount (D \ s) N (supportProduct s * p) := by
  have hprod : supportProduct (insert p s) = p * supportProduct s :=
    prod_insert (fun h ↦ hpD (hs h))
  have hsd : insert p s ⊆ insert p D := insert_subset_insert _ hs
  have hDr : ∀ q ∈ insert p D, q.Prime := by
    intro q hq
    rcases mem_insert.mp hq with he | h
    · exact he ▸ hp
    · exact hD q h
  have hFs : insert p D \ insert p s = D \ s := by
    ext q
    by_cases h : q = p
    · subst q
      simp [hpD]
    · simp [h]
  have hSl : highSlice D s N p = Slice (insert p D) (insert p s) N := by
    ext x
    by_cases hx : 1 ≤ x
    · have hx0 : x ≠ 0 := by omega
      simp only [highSlice, mem_filter, mem_slice, trace_insert hp hx0, hx, true_and]
      by_cases hpx : p ∣ x
      · have hnp : p ∉ trace D x := notMem_trace_of_notMem hpD
        have hns : p ∉ s := fun h ↦ hpD (hs h)
        have he : insert p (trace D x) = insert p s ↔ trace D x = s := by
          refine ⟨?_, congrArg (insert p)⟩
          intro h
          simpa only [erase_insert hnp, erase_insert hns] using
            congrArg (fun t : Finset ℕ ↦ t.erase p) h
        simp [hpx, he]
      · have hne : trace D x ≠ insert p s := fun he ↦
          notMem_trace_of_notMem hpD (he ▸ mem_insert_self _ _)
        simp [hpx, hne]
    · simp [highSlice, mem_slice, hx]
  rw [hSl, card_slice_eq_sift hDr hsd, hFs, hprod, Nat.mul_comm p]

private theorem sifted_multiples_card {T : Finset ℕ} {B p : ℕ}
    (hT : ∀ q ∈ T, q.Prime) (hp : p.Prime) (hpT : p ∉ T) :
    ((sifted T B).filter (p ∣ ·)).card = (sifted T (B / p)).card := by
  have hcong : ∀ q ∈ T, ∀ x : ℕ, (q ∣ p * x ↔ q ∣ x) := by
    intro q hq x
    have hnp : ¬ q ∣ p := fun h ↦ hpT (((hp.dvd_iff_eq (hT q hq).ne_one).mp h) ▸ hq)
    exact ⟨fun h ↦ ((hT q hq).dvd_mul.mp h).resolve_left hnp,
      fun h ↦ h.trans (dvd_mul_left x p)⟩
  symm
  apply card_bij (fun x _ ↦ p * x)
  · intro x hx
    obtain ⟨hx₁, hxB, hxt⟩ := (mem_sifted_dvd hT).mp hx
    refine mem_filter.mpr ⟨(mem_sifted_dvd hT).mpr ⟨Nat.mul_pos hp.pos hx₁, ?_, ?_⟩,
      dvd_mul_right p x⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hxB
    · exact fun q hq hqpx ↦ hxt q hq ((hcong q hq x).mp hqpx)
  · intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro y hy
    obtain ⟨hy, hpY⟩ := mem_filter.mp hy
    obtain ⟨x, rfl⟩ := hpY
    obtain ⟨hy₁, hyB, hyT⟩ := (mem_sifted_dvd hT).mp hy
    refine ⟨x, (mem_sifted_dvd hT).mpr ⟨Nat.pos_of_mul_pos_left hy₁, ?_, ?_⟩, rfl⟩
    · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hyB)
    · exact fun q hq hqx ↦ hyT q hq ((hcong q hq x).mpr hqx)

private theorem siftCount_insert_add {T : Finset ℕ} {N b p : ℕ}
    (hp : p.Prime) (hT : ∀ q ∈ T, q.Prime) (hpT : p ∉ T) :
    siftCount (insert p T) N b + siftCount T N (b * p) = siftCount T N b := by
  have hnew : ∀ q ∈ insert p T, q.Prime := by
    intro q hq
    rcases mem_insert.mp hq with he | h
    · exact he ▸ hp
    · exact hT q h
  have hf : sifted (insert p T) (N / b) = (sifted T (N / b)).filter (fun a ↦ ¬ p ∣ a) := by
    ext x
    simp only [mem_filter, mem_sifted_dvd hT, mem_sifted_dvd hnew, forall_mem_insert]
    tauto
  change (sifted (insert p T) (N / b)).card + (sifted T (N / (b * p))).card = _
  rw [hf, ← Nat.div_div_eq_div_mul, ← sifted_multiples_card hT hp hpT]
  rw [add_comm, card_filter_add_card_filter_not]

/-! ### A denominator-free form of the inclusion–exclusion estimate -/

private def predecessorProduct (T : Finset ℕ) : ℕ := ∏ q ∈ T, (q - 1)

private def scaledError (T : Finset ℕ) (N b : ℕ) : ℤ :=
  (b : ℤ) * supportProduct T * siftCount T N b - (N : ℤ) * predecessorProduct T

private theorem scaledError_empty {N b : ℕ} (hb : 0 < b) :
    -(b : ℤ) ≤ scaledError ∅ N b ∧ scaledError ∅ N b ≤ 0 := by
  have hS : sifted ∅ (N / b) = Icc 1 (N / b) := by simp [sifted]
  have hE : (↑(N % b) : ℤ) + ↑b * ↑(N / b) = ↑N := by
    exact_mod_cast Nat.mod_add_div N b
  have hleN : N % b ≤ b := (Nat.mod_lt N hb).le
  have hle : (↑(N % b) : ℤ) ≤ ↑b := by exact_mod_cast hleN
  have hzero : (0 : ℤ) ≤ ↑(N % b) := Int.natCast_nonneg _
  simp only [scaledError, supportProduct, predecessorProduct, prod_empty, Nat.cast_one, mul_one,
    siftCount, hS, Nat.card_Icc, Nat.add_sub_cancel]
  omega

private theorem scaledError_insert {T : Finset ℕ} {N b p : ℕ}
    (hp : p.Prime) (hT : ∀ q ∈ T, q.Prime) (hpT : p ∉ T) :
    scaledError (insert p T) N b =
      (p : ℤ) * scaledError T N b - scaledError T N (b * p) := by
  have he : (siftCount (insert p T) N b : ℤ) + siftCount T N (b * p) = siftCount T N b := by
    exact_mod_cast siftCount_insert_add (N := N) (b := b) hp hT hpT
  have hp₁ : (↑(p - 1) : ℤ) = ↑p - 1 := by
    exact_mod_cast (Int.ofNat_sub hp.one_le)
  have hs : supportProduct (insert p T) = p * supportProduct T := prod_insert hpT
  have ht : predecessorProduct (insert p T) = (p - 1) * predecessorProduct T := prod_insert hpT
  have hcast : (siftCount (insert p T) N b : ℤ) =
      siftCount T N b - siftCount T N (b * p) := by omega
  simp only [scaledError, hs, ht, Nat.cast_mul, hp₁, hcast]
  ring

private theorem scaledError_bounds {T : Finset ℕ} {N b : ℕ} (hb : 0 < b)
    (hT : ∀ q ∈ T, q.Prime) (hne : T.Nonempty) :
    -(↑(2 ^ (T.card - 1) * b * supportProduct T) : ℤ) ≤ scaledError T N b ∧
      scaledError T N b ≤ ↑(2 ^ (T.card - 1) * b * supportProduct T) := by
  induction T using Finset.induction_on generalizing b with
  | empty => exact (not_nonempty_empty hne).elim
  | insert p T hpT ih =>
    have hp := hT p (mem_insert_self _ _)
    have hprime : ∀ q ∈ T, q.Prime := fun q hq ↦ hT q (mem_insert_of_mem hq)
    have hbp := Nat.mul_pos hb hp.pos
    have hpn : (0 : ℤ) ≤ p := Int.natCast_nonneg _
    have hprod : supportProduct (insert p T) = p * supportProduct T := prod_insert hpT
    rw [scaledError_insert hp hprime hpT, card_insert_of_notMem hpT, Nat.add_sub_cancel, hprod]
    rcases T.eq_empty_or_nonempty with rfl | hne'
    · obtain ⟨hlo, hhi⟩ := scaledError_empty (N := N) hb
      obtain ⟨hlo', hhi'⟩ := scaledError_empty (N := N) hbp
      have hf₁ := mul_le_mul_of_nonneg_left hlo hpn
      have hf₂ := mul_le_mul_of_nonneg_left hhi hpn
      simp only [card_empty, pow_zero, one_mul, supportProduct, prod_empty, mul_one, Nat.cast_mul]
        at hlo' hhi' ⊢
      constructor <;> nlinarith only [hf₁, hf₂, hlo', hhi']
    · obtain ⟨hlo, hhi⟩ := ih hb hprime hne'
      obtain ⟨hlo', hhi'⟩ := ih hbp hprime hne'
      have hpred : T.card = T.card - 1 + 1 := by have := card_pos.mpr hne'; omega
      have hf₁ := mul_le_mul_of_nonneg_left hlo hpn
      have hf₂ := mul_le_mul_of_nonneg_left hhi hpn
      have hpow : (2 : ℕ) ^ T.card = 2 ^ (T.card - 1) * 2 := by
        conv_lhs => rw [hpred, pow_succ]
      rw [hpow]
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hf₁ hf₂ hlo' hhi' ⊢
      constructor <;> nlinarith only [hf₁, hf₂, hlo', hhi']

private theorem siftCount_doubles_of_density {T : Finset ℕ} {N b p : ℕ} (hT : ∀ q ∈ T, q.Prime)
    (hne : T.Nonempty) (hb : 0 < b) (hp : 2 ≤ p)
    (hbound : 3 * 2 ^ (T.card - 1) * (b * p * supportProduct T) ≤
      (p - 2) * N * predecessorProduct T) :
    2 * siftCount T N (b * p) ≤ siftCount T N b := by
  have hp₀ : 0 < p := by omega
  have hc₁ : (0 : ℤ) < ↑b * ↑p * ↑(supportProduct T) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hb hp₀) (supportProduct_pos hT)
  have he₁ := (scaledError_bounds (N := N) hb hT hne).1
  have he₂ := (scaledError_bounds (N := N) (Nat.mul_pos hb hp₀) hT hne).2
  have he₃ := mul_le_mul_of_nonneg_left he₁ (Int.natCast_nonneg p)
  have h₄ : (↑(p - 2) : ℤ) = ↑p - 2 := Int.ofNat_sub hp
  have hbi : (↑(3 * 2 ^ (T.card - 1) * (b * p * supportProduct T)) : ℤ) ≤
      ↑((p - 2) * N * predecessorProduct T) := by exact_mod_cast hbound
  have hcalc : (0 : ℤ) ≤ (↑b * ↑p * ↑(supportProduct T)) *
      ((siftCount T N b : ℤ) - 2 * siftCount T N (b * p)) := by
    simp only [scaledError, Nat.cast_mul] at he₂ he₃
    simp only [Nat.cast_mul, Nat.cast_ofNat, h₄] at hbi
    nlinarith only [he₂, he₃, hbi]
  have hresult := nonneg_of_mul_nonneg_right hcalc hc₁
  have : (2 : ℤ) * ↑(siftCount T N (b * p)) ≤ ↑(siftCount T N b) := by omega
  exact_mod_cast this

/-! ### Growth of sifted intervals from prime intervals -/

private theorem sifted_mono (T : Finset ℕ) {u v : ℕ} (h : u ≤ v) : sifted T u ⊆ sifted T v := by
  intro a ha
  obtain ⟨hi, hd⟩ := mem_filter.mp ha
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans h⟩, hd⟩

private theorem sifted_growth_allow_prime {T : Finset ℕ} {p q M : ℕ}
    (hT : ∀ r ∈ T, r.Prime) (hq : q.Prime) (hqT : q ∉ T)
    (hg : ∀ x : ℕ, x ≤ M → 2 * (sifted (insert q T) x).card ≤ (sifted (insert q T) (p * x)).card) :
    ∀ x : ℕ, x ≤ M → 2 * (sifted T x).card ≤ (sifted T (p * x)).card := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hxM
    by_cases hx : x = 0
    · simp [hx, sifted]
    have hq₀ := siftCount_insert_add (N := x) (b := 1) hq hT hqT
    have hq₁ := siftCount_insert_add (N := p * x) (b := 1) hq hT hqT
    simp only [siftCount, Nat.div_one, one_mul] at hq₀ hq₁
    have hdiv : p * (x / q) ≤ p * x / q := by
      apply (Nat.le_div_iff_mul_le hq.pos).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left p (Nat.div_mul_le_self _ _)
    have hxq := Nat.div_lt_self (Nat.pos_of_ne_zero hx) hq.one_lt
    have h₁ := (ih (x / q) hxq (hxq.le.trans hxM)).trans (card_le_card (sifted_mono T hdiv))
    have h₂ := hg x hxM
    omega

private theorem sifted_growth_of_forbid_all_small {T R : Finset ℕ} {p M : ℕ}
    (hT : ∀ q ∈ T, q.Prime) (hR : ∀ q ∈ R, q.Prime) (hsub : T ⊆ R)
    (hg : ∀ x : ℕ, x ≤ M → 2 * (sifted R x).card ≤ (sifted R (p * x)).card) :
    ∀ x : ℕ, x ≤ M → 2 * (sifted T x).card ≤ (sifted T (p * x)).card := by
  classical
  let V := R \ T
  have hU : V ∪ T = R := sdiff_union_of_subset hsub
  have haux : ∀ U : Finset ℕ, U ⊆ V → (∀ x : ℕ, x ≤ M →
      2 * (sifted (U ∪ T) x).card ≤ (sifted (U ∪ T) (p * x)).card) →
        ∀ x : ℕ, x ≤ M → 2 * (sifted T x).card ≤ (sifted T (p * x)).card := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert q U hq ih =>
      intro hUV hgrow
      have hqV := hUV (mem_insert_self _ _)
      have hqR := (mem_sdiff.mp hqV).1
      have hqT := (mem_sdiff.mp hqV).2
      have hqp := hR q hqR
      have hUT : ∀ r ∈ U ∪ T, r.Prime := by
        intro r hr
        rcases mem_union.mp hr with hr | hr
        · exact hR r (mem_sdiff.mp (hUV (mem_insert_of_mem hr))).1
        · exact hT r hr
      exact ih (fun r hr ↦ hUV (mem_insert_of_mem hr))
        (sifted_growth_allow_prime hUT hqp (by simp [hq, hqT]) (by simpa using hgrow))
  exact haux V Subset.rfl (hU ▸ hg)

private def isLargestPrime (b q : ℕ) : Prop :=
  ∀ r ∈ b.primeFactors, r ≤ q

private theorem largest_prime_mul {b q : ℕ} (hb : 0 < b) (hq : q.Prime) (hl : isLargestPrime b q) :
    q ∈ (b * q).primeFactors ∧ isLargestPrime (b * q) q := by
  unfold isLargestPrime
  rw [Nat.primeFactors_mul hb.ne' hq.ne_zero, hq.primeFactors]
  exact ⟨mem_union_right _ (mem_singleton_self _), fun r hr ↦ by
    rcases mem_union.mp hr with hr | hr
    · exact hl r hr
    · exact (mem_singleton.mp hr).le⟩

private theorem cofactor_pair_injective {x y p q : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : p.Prime) (hq : q.Prime) (hpx : isLargestPrime x p) (hqy : isLargestPrime y q)
    (he : x * p = y * q) : x = y ∧ p = q := by
  obtain ⟨hpm, hpl⟩ := largest_prime_mul hx hp hpx
  obtain ⟨hqm, hql⟩ := largest_prime_mul hy hq hqy
  have hpq : p = q := le_antisymm (hql p (he ▸ hpm)) (hpl q (he.symm ▸ hqm))
  exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos (hpq.symm ▸ he), hpq⟩

private noncomputable def oldPrimes (T : Finset ℕ) (p x b : ℕ) : Finset ℕ := by
  classical
  exact (smallPrimes (x / b)).filter fun q ↦ p ≤ q ∧ q ∉ T ∧ isLargestPrime b q

private def newPrimes (T : Finset ℕ) (p x b : ℕ) : Finset ℕ :=
  (smallPrimes (p * (x / b))).filter fun q ↦ x / b < q ∧ q ∉ T

private theorem mem_smallPrimes {k q : ℕ} : q ∈ smallPrimes k ↔ q ≤ k ∧ q.Prime := by
  simp only [smallPrimes, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.two_le, hle⟩, hp⟩⟩

private theorem mem_oldPrimes {T : Finset ℕ} {p x b q : ℕ} :
    q ∈ oldPrimes T p x b ↔ q ≤ x / b ∧ q.Prime ∧ p ≤ q ∧ q ∉ T ∧ isLargestPrime b q := by
  classical
  simp [oldPrimes, mem_smallPrimes, and_assoc]

private theorem mem_newPrimes {T : Finset ℕ} {p x b q : ℕ} :
    q ∈ newPrimes T p x b ↔ q ≤ p * (x / b) ∧ q.Prime ∧ x / b < q ∧ q ∉ T := by
  simp [newPrimes, mem_smallPrimes, and_assoc]

private theorem sifted_mul_prime {T : Finset ℕ} {b q x y : ℕ} (hT : ∀ r ∈ T, r.Prime)
    (hb : b ∈ sifted T x) (hq : q.Prime) (hqT : q ∉ T) (hle : b * q ≤ y) :
    b * q ∈ sifted T y := by
  obtain ⟨hb₁, _, hbT⟩ := (mem_sifted_dvd hT).mp hb
  refine (mem_sifted_dvd hT).mpr ⟨Nat.mul_pos hb₁ hq.pos, hle, ?_⟩
  intro r hr h
  rcases (hT r hr).dvd_mul.mp h with h | h
  · exact hbT r hr h
  · exact hqT ((hq.dvd_iff_eq (hT r hr).ne_one).mp h ▸ hr)

private theorem sifted_growth_of_prime_interval {T : Finset ℕ} {p M : ℕ} (hp : p.Prime)
    (hT : ∀ q ∈ T, q.Prime) (hpT : p ∉ T) (hsmall : ∀ q < p, q.Prime → q ∈ T)
    (hinterval : ∀ y : ℕ, p ≤ y → y ≤ M →
      ((smallPrimes y).filter fun q ↦ p ≤ q ∧ q ∉ T).card ≤
        ((smallPrimes (p * y)).filter fun q ↦ y < q ∧ q ∉ T).card) :
    ∀ x : ℕ, x ≤ M → 2 * (sifted T x).card ≤ (sifted T (p * x)).card := by
  classical
  intro x hxM
  by_cases hx0 : x = 0
  · simp [hx0, sifted]
  have hx : 0 < x := Nat.pos_of_ne_zero hx0
  let B := (sifted T x).filter fun b ↦ (oldPrimes T p x b).Nonempty
  let U := B.sigma (fun b ↦ oldPrimes T p x b)
  let V := B.sigma (fun b ↦ newPrimes T p x b)
  have hU : U.card = ((sifted T x).erase 1).card := by
    apply card_bij (fun z _ ↦ z.1 * z.2)
    · intro z hz
      obtain ⟨hb, hq⟩ := mem_sigma.mp hz
      obtain ⟨hbS, _⟩ := mem_filter.mp hb
      obtain ⟨hby, hqP, _, hqT, _⟩ := mem_oldPrimes.mp hq
      obtain ⟨hb₁, _, _⟩ := (mem_sifted_dvd hT).mp hbS
      have hlim : z.1 * z.2 ≤ x := Nat.mul_comm z.2 z.1 ▸ (Nat.le_div_iff_mul_le hb₁).mp hby
      have hgt : 1 < z.1 * z.2 := hqP.one_lt.trans_le (Nat.le_mul_of_pos_left _ hb₁)
      exact mem_erase.mpr ⟨hgt.ne', sifted_mul_prime hT hbS hqP hqT hlim⟩
    · intro y hy z hz he
      obtain ⟨hyB, hyP⟩ := mem_sigma.mp hy
      obtain ⟨hzB, hzP⟩ := mem_sigma.mp hz
      have hy₁ := ((mem_sifted_dvd hT).mp (mem_filter.mp hyB).1).1
      have hz₁ := ((mem_sifted_dvd hT).mp (mem_filter.mp hzB).1).1
      obtain ⟨_, hyp, _, _, hyl⟩ := mem_oldPrimes.mp hyP
      obtain ⟨_, hzp, _, _, hzl⟩ := mem_oldPrimes.mp hzP
      obtain ⟨he₁, he₂⟩ := cofactor_pair_injective hy₁ hz₁ hyp hzp hyl hzl he
      obtain ⟨_, _⟩ := y
      obtain ⟨_, _⟩ := z
      simp_all
    · intro a ha
      obtain ⟨ha1, haS⟩ := mem_erase.mp ha
      obtain ⟨ha₁, haN, haT⟩ := (mem_sifted_dvd hT).mp haS
      have hne : a.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      let q := a.primeFactors.max' hne
      have hqa : q ∈ a.primeFactors := max'_mem _ _
      have hqP := Nat.prime_of_mem_primeFactors hqa
      have hqn : q ∉ T := fun hq ↦ haT q hq (Nat.dvd_of_mem_primeFactors hqa)
      have hpq : p ≤ q := le_of_not_gt (fun h ↦ hqn (hsmall q h hqP))
      obtain ⟨b, hbq⟩ := Nat.dvd_of_mem_primeFactors hqa
      have hab : b * q = a := by rw [hbq, Nat.mul_comm]
      have hb₁ : 0 < b := Nat.pos_of_mul_pos_left (by omega : 0 < q * b)
      have hbD : b ∣ a := hab ▸ dvd_mul_right b q
      have hbS : b ∈ sifted T x := (mem_sifted_dvd hT).mpr ⟨hb₁,
        (Nat.le_of_dvd ha₁ hbD).trans haN, fun r hr h ↦ haT r hr (h.trans hbD)⟩
      have hlarge : isLargestPrime b q := fun r hr ↦
        le_max' _ _ (Nat.primeFactors_mono hbD (by omega) hr)
      have hqOld : q ∈ oldPrimes T p x b := mem_oldPrimes.mpr ⟨
        (Nat.le_div_iff_mul_le hb₁).mpr (by simpa [Nat.mul_comm, hab] using haN),
        hqP, hpq, hqn, hlarge⟩
      exact ⟨⟨b, q⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨hbS, q, hqOld⟩, hqOld⟩, hab⟩
  have hBdata : ∀ b ∈ B, p ≤ x / b ∧ ∀ r ∈ b.primeFactors, r ≤ x / b := by
    intro b hb
    obtain ⟨q, hq⟩ := (mem_filter.mp hb).2
    obtain ⟨hqle, _, hpq, _, hlarge⟩ := mem_oldPrimes.mp hq
    exact ⟨hpq.trans hqle, fun r hr ↦ (hlarge r hr).trans hqle⟩
  have hUV : U.card ≤ V.card := by
    rw [card_sigma, card_sigma]
    apply sum_le_sum
    intro b hb
    have hs : oldPrimes T p x b ⊆ ((smallPrimes (x / b)).filter fun q ↦ p ≤ q ∧ q ∉ T) := by
      intro q hq
      obtain ⟨hle, hp', hpq, hqT, _⟩ := mem_oldPrimes.mp hq
      exact mem_filter.mpr ⟨mem_smallPrimes.mpr ⟨hle, hp'⟩, hpq, hqT⟩
    exact (card_le_card hs).trans (hinterval _ (hBdata b hb).1 ((Nat.div_le_self _ _).trans hxM))
  let W := V.image (fun z ↦ z.1 * z.2)
  have hlV : ∀ z ∈ V, z.2.Prime ∧ 0 < z.1 ∧ isLargestPrime z.1 z.2 ∧
      z.2 ∉ T ∧ x < z.1 * z.2 ∧ z.1 * z.2 ≤ p * x := by
    intro z hz
    obtain ⟨hb, hq⟩ := mem_sigma.mp hz
    have hb₁ := ((mem_sifted_dvd hT).mp (mem_filter.mp hb).1).1
    obtain ⟨hqle, hqp, hqgt, hqN⟩ := mem_newPrimes.mp hq
    have hlt : x < z.1 * z.2 := by
      have hnd : ¬ z.2 ≤ x / z.1 := not_le.mpr hqgt
      have : ¬ z.2 * z.1 ≤ x := fun h ↦ hnd ((Nat.le_div_iff_mul_le hb₁).mpr h)
      simpa [Nat.mul_comm z.2 z.1] using (lt_of_not_ge this)
    have hle : z.1 * z.2 ≤ p * x := calc
      _ ≤ z.1 * (p * (x / z.1)) := Nat.mul_le_mul_left _ hqle
      _ = p * ((x / z.1) * z.1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left p (Nat.div_mul_le_self _ _)
    exact ⟨hqp, hb₁, fun r hr ↦ ((hBdata _ hb).2 r hr).trans hqgt.le, hqN, hlt, hle⟩
  have hWV : W.card = V.card := by
    apply card_image_iff.mpr
    intro y hy z hz he
    obtain ⟨hyp, hy₁, hyl, _⟩ := hlV y hy
    obtain ⟨hzp, hz₁, hzl, _⟩ := hlV z hz
    obtain ⟨he₁, he₂⟩ := cofactor_pair_injective hy₁ hz₁ hyp hzp hyl hzl he
    obtain ⟨_, _⟩ := y
    obtain ⟨_, _⟩ := z
    simp_all
  have hW : W ⊆ sifted T (p * x) := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    obtain ⟨hqp, _, _, hqT, _, hle⟩ := hlV z hz
    exact sifted_mul_prime hT (mem_filter.mp (mem_sigma.mp hz).1).1 hqp hqT hle
  have hWD : Disjoint (sifted T x) W := by
    rw [disjoint_left]
    intro a ha hw
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    exact (hlV z hz).2.2.2.2.1.not_ge ((mem_sifted_dvd hT).mp ha).2.1
  let k := Nat.log p x + 1
  have hl := Nat.lt_pow_succ_log_self hp.one_lt x
  have hkpos : k ≠ 0 := by dsimp [k]; omega
  have hpPow : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hkpos hp
  have hpow : p ^ k ∈ sifted T (p * x) := by
    have hle : p ^ k ≤ p * x := by
      rw [show k = Nat.log p x + 1 from rfl, pow_succ']
      exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p hx0)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pow_pos hp.pos _, hle⟩, by simpa [hpPow] using hpT⟩
  have hpX : p ^ k ∉ sifted T x := fun h ↦ hl.not_ge ((mem_sifted_dvd hT).mp h).2.1
  have hpW : p ^ k ∉ W := by
    intro h
    obtain ⟨z, hz, he⟩ := mem_image.mp h
    obtain ⟨hqp, hb, hlarge, _⟩ := hlV z hz
    have hqmem := (largest_prime_mul hb hqp hlarge).1
    rw [he, hpPow, mem_singleton] at hqmem
    exact (not_lt_of_ge (hBdata _ (mem_sigma.mp hz).1).1)
      (hqmem ▸ (mem_newPrimes.mp (mem_sigma.mp hz).2).2.2.1)
  have hsmallS : sifted T x ⊆ sifted T (p * x) :=
    sifted_mono T (Nat.le_mul_of_pos_left _ hp.pos)
  have hc := card_le_card (insert_subset hpow (union_subset hsmallS hW))
  rw [card_insert_of_notMem (by simp [hpX, hpW]), card_union_of_disjoint hWD, hWV] at hc
  have hone : 1 ∈ sifted T x := by simp [sifted, show 1 ≤ x from hx]
  have hnum := card_erase_add_one hone
  omega

/-! ### Kernel-computed prime counts for the finite interval comparisons -/

private def wheelPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

set_option maxRecDepth 4000 in
private theorem wheelPrimes_spec : wheelPrimes.toFinset = smallPrimes 54 := by decide +kernel

private def primeBit (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ (n ∈ wheelPrimes ∨ ∀ q ∈ wheelPrimes, ¬ q ∣ n))

private theorem primeBit_correct {n : ℕ} (hn : n ≤ 3000) : primeBit n = true ↔ n.Prime := by
  simp only [primeBit, decide_eq_true_eq]
  have hwheel : ∀ q ∈ wheelPrimes, q.Prime := fun q hq ↦
    (mem_smallPrimes.mp (wheelPrimes_spec ▸ List.mem_toFinset.mpr hq)).2
  refine ⟨?_, fun hp ↦ ⟨hp.two_le, ?_⟩⟩
  · rintro ⟨h₂, hm | hnd⟩
    · exact hwheel _ hm
    by_contra hp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hq₂ := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hql : n.minFac ≤ 54 := by
      by_contra! h
      have hx : 55 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm : n.minFac ∈ wheelPrimes :=
      List.mem_toFinset.mp (wheelPrimes_spec.symm ▸ mem_smallPrimes.mpr ⟨hql, hq⟩)
    exact hnd _ hm (Nat.minFac_dvd n)
  · by_cases h : n ∈ wheelPrimes
    · exact Or.inl h
    · exact Or.inr (fun q hq hd ↦ h (((hp.dvd_iff_eq (hwheel q hq).ne_one).mp hd) ▸ hq))

private def primeCountChecked (n : ℕ) : ℕ := (List.range (n + 1)).countP primeBit

private theorem primeCount_eq_checked {n : ℕ} (hn : n ≤ 3000) :
    n.primeCounting = primeCountChecked n := by
  unfold Nat.primeCounting Nat.primeCounting' Nat.count primeCountChecked
  apply List.countP_congr
  intro q hq
  have hql : q ≤ 3000 := (Nat.le_of_lt_succ (List.mem_range.mp hq)).trans hn
  simp only [decide_eq_true_eq]
  exact (primeBit_correct hql).symm

/-! ### A coarse prime interval bound for scales at least 23 -/

private theorem smallPrimes_eq_primesLE (x : ℕ) : smallPrimes x = Nat.primesLE x := by
  ext q
  rw [mem_smallPrimes, Nat.mem_primesLE]

private theorem primeCount_mul_23_large {x : ℕ} (hx : 256 ≤ x) :
    3 * x.primeCounting ≤ (23 * x).primeCounting := by
  let y : ℝ := x
  let L := Real.log 2
  let t := Real.sqrt y
  have hy : (256 : ℝ) ≤ y := by
    change (256 : ℝ) ≤ (x : ℝ)
    exact_mod_cast hx
  have hy1 : 1 < y := by linarith
  have hy0 : 0 ≤ y := hy1.le.trans' (by norm_num)
  have hypos : 0 < y := lt_trans zero_lt_one hy1
  have hL : (1 / 2 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
    dsimp [L]
    linarith
  have ht : 16 ≤ t := by
    have h := Real.sqrt_le_sqrt hy
    have h₀ : Real.sqrt (256 : ℝ) = 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [h₀] using h
  have htpos : 0 < t := by linarith
  have htsq : t * t = y := by simpa only [pow_two] using Real.sq_sqrt hy0
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hlogt : Real.log y = 2 * Real.log t := by
    rw [← htsq, Real.log_mul htpos.ne' htpos.ne']
    ring
  have hlog16 : Real.log (16 : ℝ) = 4 * L := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num [L]
  have hsqrtlog : Real.log y ≤ (L / 2) * t := by
    have h := Real.log_le_sub_one_of_pos (div_pos htpos (by norm_num : (0 : ℝ) < 16))
    rw [Real.log_div htpos.ne' (by norm_num), hlog16] at h
    have hm := mul_nonneg (show 0 ≤ L / 2 - 1 / 8 by linarith) (show 0 ≤ t - 16 by linarith)
    rw [hlogt]
    nlinarith only [h, hm]
  have hsqrtlog' : t * Real.log y ≤ (L / 2) * y := calc
    _ = Real.log y * t := mul_comm _ _
    _ ≤ ((L / 2) * t) * t := mul_le_mul_of_nonneg_right hsqrtlog htpos.le
    _ = _ := by rw [mul_assoc, htsq]
  have hlog4 : Real.log (4 : ℝ) = 2 * L := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num [L]
  have hfloor : ⌊y⌋₊ = x := by simp [y]
  have hc := Chebyshev.pi_le_log4_mul_div hy1
  rw [hfloor, hlog4] at hc
  change (x.primeCounting : ℝ) ≤ 2 * L * y / Real.log t + t at hc
  have htlog : 0 < Real.log t := by linarith [hlogt]
  have hc' := (le_div_iff₀ htlog).mp
    (show (x.primeCounting : ℝ) - t ≤ 2 * L * y / Real.log t by linarith)
  have hupper : (x.primeCounting : ℝ) * Real.log y ≤ (9 / 2) * L * y := by
    rw [hlogt] at hsqrtlog' ⊢
    nlinarith only [hc', hsqrtlog']
  have hlog256 : Real.log (256 : ℝ) = 8 * L := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num [L]
  have hlog32 : Real.log (32 : ℝ) = 5 * L := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num [L]
  have hlowLog : 8 * L ≤ Real.log y := hlog256 ▸ Real.log_le_log (by norm_num) hy
  have h23Log : Real.log (23 : ℝ) ≤ 5 * L := hlog32 ▸ Real.log_le_log (by norm_num) (by norm_num)
  have hll : Real.log (23 * y) ≤ (13 / 8) * Real.log y := by
    rw [Real.log_mul (by norm_num) hypos.ne']
    linarith
  have h4 : 4 ≤ 23 * x := by omega
  have hlower := Chebyshev.pi_ge_of_four_le h4
  push_cast at hlower
  change 23 * y * L / Real.log (23 * y) ≤ ((23 * x).primeCounting : ℝ) at hlower
  have hLpos : 0 < L := by linarith
  have hlog23y := Real.log_pos (show 1 < 23 * y by linarith)
  have hlow := (div_le_iff₀ hlog23y).mp hlower
  have hbound := mul_le_mul_of_nonneg_left hll
    (show 0 ≤ (3 : ℝ) * (x.primeCounting : ℝ) by positivity)
  have hbound' := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (3 * (13 / 8) : ℝ) by norm_num)
  have hm := mul_nonneg hLpos.le hypos.le
  have hgoal : (3 : ℝ) * (x.primeCounting : ℝ) ≤ ((23 * x).primeCounting : ℝ) := by
    apply le_of_mul_le_mul_right _ hlog23y
    nlinarith only [hbound, hbound', hlow, hm]
  exact_mod_cast hgoal

set_option maxRecDepth 10000 in
private theorem primeCount_mul_23 {x : ℕ} (hx : 23 ≤ x) :
    3 * x.primeCounting ≤ (23 * x).primeCounting := by
  by_cases hlarge : 256 ≤ x
  · exact primeCount_mul_23_large hlarge
  by_cases hsmall : x ≤ 59
  · have h₀ : 3 * (59 : ℕ).primeCounting ≤ (529 : ℕ).primeCounting := by
      rw [primeCount_eq_checked (n := 59) (by decide), primeCount_eq_checked (n := 529) (by decide)]
      decide +kernel
    exact (Nat.mul_le_mul_left 3 (Nat.monotone_primeCounting hsmall)).trans
      (h₀.trans (Nat.monotone_primeCounting (by omega)))
  · have h₀ : 3 * (255 : ℕ).primeCounting ≤ (1380 : ℕ).primeCounting := by
      rw [primeCount_eq_checked (n := 255) (by decide),
        primeCount_eq_checked (n := 1380) (by decide)]
      decide +kernel
    exact (Nat.mul_le_mul_left 3 (Nat.monotone_primeCounting (by omega))).trans
      (h₀.trans (Nat.monotone_primeCounting (by omega)))

private theorem primeCount_mul_13_large {x : ℕ} (hx : 1024 ≤ x) :
    2 * x.primeCounting ≤ (13 * x).primeCounting := by
  let y : ℝ := x
  let L := Real.log 2
  let t := Real.sqrt y
  have hy : (1024 : ℝ) ≤ y := by
    change (1024 : ℝ) ≤ (x : ℝ)
    exact_mod_cast hx
  have hy1 : 1 < y := by linarith
  have hy0 : 0 ≤ y := hy1.le.trans' (by norm_num)
  have hypos : 0 < y := lt_trans zero_lt_one hy1
  have hL : (1 / 2 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
    dsimp [L]
    linarith
  have ht : 32 ≤ t := by
    have h := Real.sqrt_le_sqrt hy
    have h₀ : Real.sqrt (1024 : ℝ) = 32 := by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [h₀] using h
  have htpos : 0 < t := by linarith
  have htsq : t * t = y := by simpa only [pow_two] using Real.sq_sqrt hy0
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hlogt : Real.log y = 2 * Real.log t := by
    rw [← htsq, Real.log_mul htpos.ne' htpos.ne']
    ring
  have hlog32 : Real.log (32 : ℝ) = 5 * L := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num [L]
  have hsqrtlog : Real.log y ≤ ((5 / 16) * L) * t := by
    have h := Real.log_le_sub_one_of_pos (div_pos htpos (by norm_num : (0 : ℝ) < 32))
    rw [Real.log_div htpos.ne' (by norm_num), hlog32] at h
    have hm := mul_nonneg (show 0 ≤ (5 / 16) * L - 1 / 16 by linarith) (show 0 ≤ t - 32 by linarith)
    rw [hlogt]
    nlinarith only [h, hm]
  have hsqrtlog' : t * Real.log y ≤ ((5 / 16) * L) * y := calc
    _ = Real.log y * t := mul_comm _ _
    _ ≤ (((5 / 16) * L) * t) * t := mul_le_mul_of_nonneg_right hsqrtlog htpos.le
    _ = _ := by rw [mul_assoc, htsq]
  have hlog4 : Real.log (4 : ℝ) = 2 * L := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num [L]
  have hfloor : ⌊y⌋₊ = x := by simp [y]
  have hc := Chebyshev.pi_le_log4_mul_div hy1
  rw [hfloor, hlog4] at hc
  change (x.primeCounting : ℝ) ≤ 2 * L * y / Real.log t + t at hc
  have htlog : 0 < Real.log t := by linarith [hlogt]
  have hc' := (le_div_iff₀ htlog).mp
    (show (x.primeCounting : ℝ) - t ≤ 2 * L * y / Real.log t by linarith)
  have hupper : (x.primeCounting : ℝ) * Real.log y ≤ (69 / 16) * L * y := by
    rw [hlogt] at hsqrtlog' ⊢
    nlinarith only [hc', hsqrtlog']
  have hlog1024 : Real.log (1024 : ℝ) = 10 * L := by
    rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]
    norm_num [L]
  have hlog16 : Real.log (16 : ℝ) = 4 * L := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num [L]
  have hlowLog : 10 * L ≤ Real.log y := hlog1024 ▸ Real.log_le_log (by norm_num) hy
  have h13Log : Real.log (13 : ℝ) ≤ 4 * L := hlog16 ▸ Real.log_le_log (by norm_num) (by norm_num)
  have hll : Real.log (13 * y) ≤ (7 / 5) * Real.log y := by
    rw [Real.log_mul (by norm_num) hypos.ne']
    linarith
  have h4 : 4 ≤ 13 * x := by omega
  have hlower := Chebyshev.pi_ge_of_four_le h4
  push_cast at hlower
  change 13 * y * L / Real.log (13 * y) ≤ ((13 * x).primeCounting : ℝ) at hlower
  have hLpos : 0 < L := by linarith
  have hlog13y := Real.log_pos (show 1 < 13 * y by linarith)
  have hlow := (div_le_iff₀ hlog13y).mp hlower
  have hbound := mul_le_mul_of_nonneg_left hll
    (show 0 ≤ (2 : ℝ) * (x.primeCounting : ℝ) by positivity)
  have hbound' := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (2 * (7 / 5) : ℝ) by norm_num)
  have hm := mul_nonneg hLpos.le hypos.le
  have hgoal : (2 : ℝ) * (x.primeCounting : ℝ) ≤ ((13 * x).primeCounting : ℝ) := by
    apply le_of_mul_le_mul_right _ hlog13y
    nlinarith only [hbound, hbound', hlow, hm]
  exact_mod_cast hgoal

/-! ### Combining prime-interval and density estimates for the outside cutoff -/

private theorem smallPrimes_mono {a b : ℕ} (h : a ≤ b) : smallPrimes a ⊆ smallPrimes b :=
  fun _ hq ↦ mem_smallPrimes.mpr ⟨(mem_smallPrimes.mp hq).1.trans h, (mem_smallPrimes.mp hq).2⟩

private def upperQ (N p : ℕ) : Finset ℕ := N.primeFactors.filter (p < ·)

private theorem outsideBase_split {N p : ℕ} (hp : p ∉ N.primeFactors) :
    outsideBase N (p - 1) = smallPrimes (p - 1) ∪ upperQ N p := by
  ext q
  simp only [outsideBase, upperQ, mem_union, mem_filter, mem_smallPrimes]
  constructor
  · rintro (hq | hq)
    · by_cases hlt : p < q
      · exact Or.inr ⟨hq, hlt⟩
      · have hne : q ≠ p := fun he ↦ hp (he ▸ hq)
        exact Or.inl ⟨by omega, Nat.prime_of_mem_primeFactors hq⟩
    · exact Or.inl hq
  · rintro (hq | ⟨hq, _⟩)
    · exact Or.inr hq
    · exact Or.inl hq

private theorem outside_sifted_growth_of_intervals {T₁ T₂ : Finset ℕ} {p M : ℕ}
    (hp : p.Prime) (h₁ : T₁ ⊆ smallPrimes (p - 1))
    (h₂ : ∀ q ∈ T₂, p < q ∧ q.Prime)
    (hπ : ∀ y, p ≤ y → y ≤ M →
      2 * y.primeCounting + T₂.card ≤ (p * y).primeCounting + (p - 1).primeCounting) :
    ∀ x ≤ M, 2 * (sifted (T₁ ∪ T₂) x).card ≤ (sifted (T₁ ∪ T₂) (p * x)).card := by
  let U := smallPrimes (p - 1)
  let R := U ∪ T₂
  have hpR : p ∉ R := by
    intro h
    rcases mem_union.mp h with h | h
    · have := (mem_smallPrimes.mp h).1
      have := hp.pos
      omega
    · exact (h₂ p h).1.false
  have hR : ∀ q ∈ R, q.Prime := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · exact (mem_smallPrimes.mp hq).2
    · exact (h₂ q hq).2
  have hsub : T₁ ∪ T₂ ⊆ R := union_subset_union h₁ Subset.rfl
  apply sifted_growth_of_forbid_all_small (fun q hq ↦ hR q (hsub hq)) hR hsub
  refine sifted_growth_of_prime_interval hp hR hpR ?_ ?_
  · exact fun q hq hqP ↦ mem_union_left _ (mem_smallPrimes.mpr ⟨by omega, hqP⟩)
  · intro y hy hyM
    let A := smallPrimes y \ U
    let B := smallPrimes (p * y) \ smallPrimes y
    have hA : ((smallPrimes y).filter fun q ↦ p ≤ q ∧ q ∉ R) ⊆ A := by
      intro q hq
      exact mem_sdiff.mpr ⟨(mem_filter.mp hq).1,
        fun hu ↦ (mem_filter.mp hq).2.2 (mem_union_left _ hu)⟩
    have hB : B \ T₂ ⊆ ((smallPrimes (p * y)).filter fun q ↦ y < q ∧ q ∉ R) := by
      intro q hq
      obtain ⟨hb, hnT⟩ := mem_sdiff.mp hq
      obtain ⟨hbig, hnsmall⟩ := mem_sdiff.mp hb
      have hqy : y < q := lt_of_not_ge fun h ↦
        hnsmall (mem_smallPrimes.mpr ⟨h, (mem_smallPrimes.mp hbig).2⟩)
      exact mem_filter.mpr ⟨hbig, hqy, fun h ↦ (mem_union.mp h).elim
        (fun hu ↦ hnsmall (smallPrimes_mono (by omega) hu)) hnT⟩
    have hAs : A.card + U.card = (smallPrimes y).card :=
      card_sdiff_add_card_eq_card (smallPrimes_mono (by omega))
    have hBs : B.card + (smallPrimes y).card = (smallPrimes (p * y)).card :=
      card_sdiff_add_card_eq_card (smallPrimes_mono (Nat.le_mul_of_pos_left _ hp.pos))
    have hBcard := card_le_card (inter_subset_right : B ∩ T₂ ⊆ T₂)
    have hBsep := card_sdiff_add_card_inter B T₂
    have hAs' := hπ y hy hyM
    simp only [smallPrimes_eq_primesLE, Nat.primesLE_card_eq_primeCounting] at hAs hBs
    change A.card + (smallPrimes (p - 1)).card = y.primeCounting at hAs
    rw [smallPrimes_eq_primesLE, Nat.primesLE_card_eq_primeCounting] at hAs
    exact (card_le_card hA).trans ((show A.card ≤ (B \ T₂).card by omega).trans (card_le_card hB))

private theorem power_bound_many_large {p r s : ℕ} (hp : 5 ≤ p) (hr : 2 * s ≤ r) :
    3 * 2 ^ r * p ^ s ≤ (p - 2) * p ^ r := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
  have h4 : 4 ^ s ≤ p ^ s := Nat.pow_le_pow_left (by omega) s
  have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left (by omega) k
  have h3 : 3 ≤ p - 2 := by omega
  rw [hk, pow_add, pow_add, two_mul, pow_add, ← mul_pow]
  norm_num only [Nat.reduceMul]
  calc
    3 * (4 ^ s * 2 ^ k) * p ^ s ≤ (p - 2) * (p ^ s * p ^ k) * p ^ s :=
      Nat.mul_le_mul (Nat.mul_le_mul h3 (Nat.mul_le_mul h4 h2)) le_rfl
    _ = (p - 2) * (p ^ s * p ^ s * p ^ k) := by ac_rfl
    _ = _ := by rw [pow_add]

private theorem power_le_predecessorProduct {T : Finset ℕ} {p : ℕ}
    (h : ∀ q ∈ T, p ≤ q - 1) : p ^ T.card ≤ predecessorProduct T := by
  rw [← prod_const]
  exact prod_le_prod h

private theorem two_pow_pred_card_le {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) :
    2 ^ (T.card - 1) ≤ predecessorProduct T := by
  have hpow : 2 ^ (T.erase 2).card ≤ predecessorProduct (T.erase 2) := by
    apply power_le_predecessorProduct
    intro q hq
    obtain ⟨hne, hq'⟩ := mem_erase.mp hq
    have := (hT q hq').two_le
    omega
  by_cases hm : 2 ∈ T
  · have he : predecessorProduct (T.erase 2) = predecessorProduct T := by
      have e := prod_erase_mul T (fun q ↦ q - 1) hm
      change predecessorProduct (T.erase 2) * (2 - 1) = predecessorProduct T at e
      simpa using e
    rwa [card_erase_of_mem hm, he] at hpow
  · rw [erase_eq_of_notMem hm] at hpow
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)).trans hpow

private theorem siftCount_empty_doubles {N b p : ℕ} (hp : 2 ≤ p) :
    2 * siftCount ∅ N (b * p) ≤ siftCount ∅ N b := by
  have hempty (z : ℕ) : (sifted ∅ z).card = z := by
    have h : sifted ∅ z = Icc 1 z := by simp [sifted]
    simp [h]
  simp only [siftCount, hempty, ← Nat.div_div_eq_div_mul]
  calc
    2 * (N / b / p) ≤ p * (N / b / p) := Nat.mul_le_mul_right _ hp
    _ ≤ N / b := Nat.mul_div_le _ _

private theorem siftCount_outside_large_density {N b p : ℕ} {L H T₁ T₂ : Finset ℕ}
    (hN : 0 < N) (hb : 0 < b) (hp : 2 ≤ p) (h₁ : ∀ q ∈ T₁, q.Prime)
    (h₂ : ∀ q ∈ T₂, q.Prime) (hd : Disjoint T₁ T₂)
    (heq : b * p * supportProduct (T₁ ∪ T₂) = supportProduct L * supportProduct H)
    (hdiv : supportProduct H ∣ N)
    (hbound : 3 * 2 ^ T₂.card * supportProduct L ≤ (p - 2) * predecessorProduct T₂) :
    2 * siftCount (T₁ ∪ T₂) N (b * p) ≤ siftCount (T₁ ∪ T₂) N b := by
  rcases (T₁ ∪ T₂).eq_empty_or_nonempty with he | hn
  · simpa [he] using (siftCount_empty_doubles (N := N) (b := b) hp)
  have hT : ∀ q ∈ T₁ ∪ T₂, q.Prime := fun q hq ↦ (mem_union.mp hq).elim (h₁ q) (h₂ q)
  refine siftCount_doubles_of_density hT hn hb hp ?_
  have hT₁ := two_pow_pred_card_le h₁
  have e : (T₁ ∪ T₂).card - 1 ≤ T₁.card - 1 + T₂.card := by rw [card_union_of_disjoint hd]; omega
  have hh : supportProduct H ≤ N := Nat.le_of_dvd hN hdiv
  have hprod : predecessorProduct (T₁ ∪ T₂) = predecessorProduct T₁ * predecessorProduct T₂ :=
    prod_union hd
  rw [heq, hprod]
  calc
    3 * 2 ^ ((T₁ ∪ T₂).card - 1) * (supportProduct L * supportProduct H) ≤
        3 * (2 ^ (T₁.card - 1) * 2 ^ T₂.card) * (supportProduct L * supportProduct H) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) e))
    _ = (3 * 2 ^ T₂.card * supportProduct L) * (2 ^ (T₁.card - 1)) * supportProduct H := by ac_rfl
    _ ≤ ((p - 2) * predecessorProduct T₂) * predecessorProduct T₁ * N :=
      Nat.mul_le_mul (Nat.mul_le_mul hbound hT₁) hh
    _ = (p - 2) * N * (predecessorProduct T₁ * predecessorProduct T₂) := by ac_rfl

private theorem siftCount_doubles_of_sifted_growth {T : Finset ℕ} {N b p : ℕ} (_hb : 0 < b)
    (_hp : 0 < p) (h : 2 * (sifted T (N / (b * p))).card ≤
      (sifted T (p * (N / (b * p)))).card) :
    2 * siftCount T N (b * p) ≤ siftCount T N b := by
  apply h.trans (card_le_card (sifted_mono T ?_))
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

/-! ### Small outside primes: fixed bounds and finite prime-count certificates -/

private theorem scaled_product_ratio {S : Finset ℕ} {a b k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hk : S.card ≤ k) (hf : ∀ q ∈ S, a * q ≤ b * (q - 1))
    {C : ℕ} (hc : b ^ k ≤ C * a ^ k) : supportProduct S ≤ C * predecessorProduct S := by
  have hprod : a ^ S.card * supportProduct S ≤ b ^ S.card * predecessorProduct S := by
    simp only [supportProduct, predecessorProduct, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod hf
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have hbp : a ^ j ≤ b ^ j := Nat.pow_le_pow_left hab _
  have hpows : a ^ S.card * a ^ j = a ^ k := by rw [← pow_add, ← hj]
  have hmul : a ^ k * supportProduct S ≤ a ^ k * (C * predecessorProduct S) := calc
    _ = a ^ j * (a ^ S.card * supportProduct S) := by rw [← hpows]; ac_rfl
    _ ≤ b ^ j * (b ^ S.card * predecessorProduct S) := Nat.mul_le_mul hbp hprod
    _ = b ^ k * predecessorProduct S := by rw [hj, pow_add]; ac_rfl
    _ ≤ (C * a ^ k) * predecessorProduct S := Nat.mul_le_mul_right _ hc
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos ha _)

private theorem supportProduct_sub_ratio {S R : Finset ℕ} (hSR : S ⊆ R)
    (hR : ∀ q ∈ R, 2 ≤ q) {C : ℕ} (hC : supportProduct R ≤ C * predecessorProduct R) :
    supportProduct S ≤ C * predecessorProduct S := by
  have hd : Disjoint (R \ S) S := disjoint_sdiff.symm
  have hu : (R \ S) ∪ S = R := sdiff_union_of_subset hSR
  have hun := congrArg supportProduct hu
  have hup := congrArg predecessorProduct hu
  change supportProduct ((R \ S) ∪ S) = _ at hun
  change predecessorProduct ((R \ S) ∪ S) = _ at hup
  have hnon : 0 < predecessorProduct (R \ S) :=
    prod_pos fun q hq ↦ by have := hR q (mem_sdiff.mp hq).1; omega
  have hmon : predecessorProduct (R \ S) ≤ supportProduct (R \ S) :=
    prod_le_prod fun q _ ↦ Nat.sub_le q 1
  have hs : supportProduct ((R \ S) ∪ S) = supportProduct (R \ S) * supportProduct S :=
    prod_union hd
  have ht : predecessorProduct ((R \ S) ∪ S) = predecessorProduct (R \ S) * predecessorProduct S :=
    prod_union hd
  rw [hs] at hun
  rw [ht] at hup
  rw [← hun, ← hup] at hC
  exact Nat.le_of_mul_le_mul_left (calc
    predecessorProduct (R \ S) * supportProduct S ≤ supportProduct (R \ S) * supportProduct S :=
      Nat.mul_le_mul_right _ hmon
    _ ≤ C * (predecessorProduct (R \ S) * predecessorProduct S) := hC
    _ = predecessorProduct (R \ S) * (C * predecessorProduct S) := by ac_rfl) hnon

private theorem small_forbidden_ratio {T₁ T₂ : Finset ℕ} {p : ℕ} (hp₁ : 5 ≤ p) (hp₂ : p < 23)
    (h₁ : T₁ ⊆ smallPrimes (p - 1)) (h₂ : ∀ q ∈ T₂, p < q ∧ q.Prime)
    (hd : Disjoint T₁ T₂) (h₂c : T₂.card ≤ 6) :
    supportProduct (T₁ ∪ T₂) ≤ 18 * predecessorProduct (T₁ ∪ T₂) := by
  have he : smallPrimes (p - 1) ⊆ smallPrimes 21 := smallPrimes_mono (by omega)
  have hb₁ : supportProduct T₁ ≤ 6 * predecessorProduct T₁ :=
    supportProduct_sub_ratio (h₁.trans he) (fun q hq ↦ (mem_smallPrimes.mp hq).2.two_le) (by decide)
  have hb₂ : supportProduct T₂ ≤ 3 * predecessorProduct T₂ := by
    apply scaled_product_ratio (a := 6) (b := 7) (k := 6) (by decide) (by decide) h₂c ?_ (by decide)
    intro q hq
    obtain ⟨hlt, hpq⟩ := h₂ q hq
    have hne : q ≠ 6 := by
      intro heq
      subst q
      exact (by decide : ¬ Nat.Prime 6) hpq
    omega
  have hP : supportProduct (T₁ ∪ T₂) = supportProduct T₁ * supportProduct T₂ := prod_union hd
  have hQ : predecessorProduct (T₁ ∪ T₂) = predecessorProduct T₁ * predecessorProduct T₂ :=
    prod_union hd
  rw [hP, hQ]
  exact (Nat.mul_le_mul hb₁ hb₂).trans_eq (by ring)

private theorem siftCount_doubles_of_ratio {T : Finset ℕ} {N b p C M : ℕ}
    (hp : 2 ≤ p) (hb : 0 < b) (hT : ∀ q ∈ T, q.Prime)
    (hR : supportProduct T ≤ C * predecessorProduct T)
    (hM : M ≤ N / (b * p)) (hnum : 3 * 2 ^ (T.card - 1) * C ≤ (p - 2) * M) :
    2 * siftCount T N (b * p) ≤ siftCount T N b := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact siftCount_empty_doubles hp
  have hbp : 0 < b * p := Nat.mul_pos hb (by omega)
  have hN : (b * p) * M ≤ N := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hbp).mp hM
  apply siftCount_doubles_of_density hT hne hb hp
  calc
    _ ≤ 3 * 2 ^ (T.card - 1) * (b * p * (C * predecessorProduct T)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR)
    _ = (3 * 2 ^ (T.card - 1) * C) * (b * p) * predecessorProduct T := by ac_rfl
    _ ≤ ((p - 2) * M) * (b * p) * predecessorProduct T :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnum)
    _ = (p - 2) * ((b * p) * M) * predecessorProduct T := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)

private def smallR (p : ℕ) : ℕ :=
  if p ≤ 11 then 4 else if p = 13 then 5 else if p = 17 then 6 else 7

private def smallM (p : ℕ) : ℕ :=
  if p ≤ 11 then 512 else if p = 13 then 2048 else if p = 17 then 4096 else 16384

private theorem small_odd_prime_cases {p : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p < 23) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  interval_cases p <;> first | decide | norm_num at hp

private theorem smallR_large_enough {p r : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p < 23)
    (hr : smallR p ≤ r) :
    3 * 2 ^ r * supportProduct (smallPrimes p) ≤ (p - 2) * p ^ r := by
  have hbase : 3 * 2 ^ smallR p * supportProduct (smallPrimes p) ≤ (p - 2) * p ^ smallR p := by
    rcases small_odd_prime_cases hp hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  have hpow : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left (by omega) j
  rw [hj, pow_add, pow_add]
  calc
    _ = (3 * 2 ^ smallR p * supportProduct (smallPrimes p)) * 2 ^ j := by ac_rfl
    _ ≤ ((p - 2) * p ^ smallR p) * p ^ j := Nat.mul_le_mul hbase hpow
    _ = _ := by ac_rfl

private theorem smallM_large_enough {p : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p < 23)
    {T₁ T₂ : Finset ℕ} (h₁ : T₁ ⊆ smallPrimes (p - 1))
    (h₂ : T₂.card < smallR p) (hd : Disjoint T₁ T₂) :
    3 * 2 ^ ((T₁ ∪ T₂).card - 1) * 18 ≤ (p - 2) * smallM p := by
  have h1 := card_le_card h₁
  have h2 : T₂.card ≤ smallR p - 1 := by omega
  have hlt : (T₁ ∪ T₂).card - 1 ≤ (smallPrimes (p - 1)).card + (smallR p - 1) - 1 := by
    rw [card_union_of_disjoint hd]
    omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
  apply (Nat.mul_le_mul_right 18 (Nat.mul_le_mul_left 3 hpow)).trans
  rcases small_odd_prime_cases hp hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem smallR_card_le_six {p : ℕ} {T : Finset ℕ} (h : T.card < smallR p) : T.card ≤ 6 := by
  have hr : smallR p ≤ 7 := by unfold smallR; split_ifs <;> decide
  omega

private theorem grow_primeCount_on_block {p y a b e : ℕ} (ha : a ≤ y) (hb : y ≤ b)
    (h : 2 * b.primeCounting + e ≤ (p * a).primeCounting) :
    2 * y.primeCounting + e ≤ (p * y).primeCounting := by
  have hl := Nat.monotone_primeCounting hb
  have hr := Nat.monotone_primeCounting (Nat.mul_le_mul_left p ha)
  omega

/-! Fixed comparisons between endpoint prime counts; monotonicity covers each interval. -/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
-- The kernel evaluates prime counts at the concrete endpoints.
private theorem primeCount_mul_5_small {y : ℕ} (hpy : 5 ≤ y) (hy : y ≤ 511) :
    2 * y.primeCounting + 1 ≤ (5 * y).primeCounting := by
  by_cases h0 : y ≤ 10
  · exact grow_primeCount_on_block (p := 5) (a := 5) (b := 10) (e := 1)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 10) (by decide),
          primeCount_eq_checked (n := 25) (by decide)]
        decide +kernel)
  by_cases h1 : y ≤ 18
  · exact grow_primeCount_on_block (p := 5) (a := 11) (b := 18) (e := 1)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 18) (by decide),
          primeCount_eq_checked (n := 55) (by decide)]
        decide +kernel)
  by_cases h2 : y ≤ 36
  · exact grow_primeCount_on_block (p := 5) (a := 19) (b := 36) (e := 1)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 36) (by decide),
          primeCount_eq_checked (n := 95) (by decide)]
        decide +kernel)
  by_cases h3 : y ≤ 72
  · exact grow_primeCount_on_block (p := 5) (a := 37) (b := 72) (e := 1)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 72) (by decide),
          primeCount_eq_checked (n := 185) (by decide)]
        decide +kernel)
  by_cases h4 : y ≤ 150
  · exact grow_primeCount_on_block (p := 5) (a := 73) (b := 150) (e := 1)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 150) (by decide),
          primeCount_eq_checked (n := 365) (by decide)]
        decide +kernel)
  by_cases h5 : y ≤ 259
  · exact grow_primeCount_on_block (p := 5) (a := 151) (b := 259) (e := 1)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 259) (by decide),
          primeCount_eq_checked (n := 755) (by decide)]
        decide +kernel)
  exact grow_primeCount_on_block (p := 5) (a := 260) (b := 511) (e := 1)
    (by omega) (by omega) (by
      rw [primeCount_eq_checked (n := 511) (by decide),
        primeCount_eq_checked (n := 1300) (by decide)]
      decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
-- The kernel evaluates prime counts at the concrete endpoints.
private theorem primeCount_mul_7_small {y : ℕ} (hpy : 7 ≤ y) (hy : y ≤ 511) :
    2 * y.primeCounting + 0 ≤ (7 * y).primeCounting := by
  by_cases h0 : y ≤ 18
  · exact grow_primeCount_on_block (p := 7) (a := 7) (b := 18) (e := 0)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 18) (by decide),
          primeCount_eq_checked (n := 49) (by decide)]
        decide +kernel)
  by_cases h1 : y ≤ 58
  · exact grow_primeCount_on_block (p := 7) (a := 19) (b := 58) (e := 0)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 58) (by decide),
          primeCount_eq_checked (n := 133) (by decide)]
        decide +kernel)
  by_cases h2 : y ≤ 178
  · exact grow_primeCount_on_block (p := 7) (a := 59) (b := 178) (e := 0)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 178) (by decide),
          primeCount_eq_checked (n := 413) (by decide)]
        decide +kernel)
  exact grow_primeCount_on_block (p := 7) (a := 179) (b := 511) (e := 0)
    (by omega) (by omega) (by
      rw [primeCount_eq_checked (n := 511) (by decide),
        primeCount_eq_checked (n := 1253) (by decide)]
      decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
-- The kernel evaluates prime counts at the concrete endpoints.
private theorem primeCount_mul_11_small {y : ℕ} (hpy : 11 ≤ y) (hy : y ≤ 511) :
    2 * y.primeCounting + 0 ≤ (11 * y).primeCounting := by
  by_cases h0 : y ≤ 52
  · exact grow_primeCount_on_block (p := 11) (a := 11) (b := 52) (e := 0)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 52) (by decide),
          primeCount_eq_checked (n := 121) (by decide)]
        decide +kernel)
  by_cases h1 : y ≤ 149
  · exact grow_primeCount_on_block (p := 11) (a := 53) (b := 149) (e := 0)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 149) (by decide),
          primeCount_eq_checked (n := 583) (by decide)]
        decide +kernel)
  exact grow_primeCount_on_block (p := 11) (a := 150) (b := 511) (e := 0)
    (by omega) (by omega) (by
      rw [primeCount_eq_checked (n := 511) (by decide),
        primeCount_eq_checked (n := 1650) (by decide)]
      decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
-- The kernel evaluates prime counts at the concrete endpoints.
private theorem primeCount_mul_13_small {y : ℕ} (hpy : 13 ≤ y) (hy : y ≤ 1023) :
    2 * y.primeCounting + 0 ≤ (13 * y).primeCounting := by
  by_cases h0 : y ≤ 70
  · exact grow_primeCount_on_block (p := 13) (a := 13) (b := 70) (e := 0)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 70) (by decide),
          primeCount_eq_checked (n := 169) (by decide)]
        decide +kernel)
  by_cases h1 : y ≤ 219
  · exact grow_primeCount_on_block (p := 13) (a := 71) (b := 219) (e := 0)
      (by omega) (by omega) (by
        rw [primeCount_eq_checked (n := 219) (by decide),
          primeCount_eq_checked (n := 923) (by decide)]
        decide +kernel)
  exact grow_primeCount_on_block (p := 13) (a := 220) (b := 1023) (e := 0)
    (by omega) (by omega) (by
      rw [primeCount_eq_checked (n := 1023) (by decide),
        primeCount_eq_checked (n := 2860) (by decide)]
      decide +kernel)

private theorem smallPrimeCount_certificate {p y : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p < 23)
    (hpy : p ≤ y) (hy : y < smallM p) :
    2 * y.primeCounting + (if p = 5 then 1 else 0) ≤ (p * y).primeCounting := by
  by_cases hbig : 13 ≤ p
  · have hy₁₃ : 13 ≤ y := hbig.trans hpy
    have hle : 2 * y.primeCounting ≤ (13 * y).primeCounting := by
      by_cases h : 1024 ≤ y
      · exact primeCount_mul_13_large h
      · simpa using primeCount_mul_13_small hy₁₃ (by omega)
    simpa [show p ≠ 5 by omega] using
      hle.trans (Nat.monotone_primeCounting (Nat.mul_le_mul_right y hbig))
  rcases small_odd_prime_cases hp hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [smallM] at hy
    exact primeCount_mul_5_small hpy (by omega)
  · norm_num [smallM] at hy
    exact primeCount_mul_7_small hpy (by omega)
  · norm_num [smallM] at hy
    exact primeCount_mul_11_small hpy (by omega)
  · omega
  · omega
  · omega

private theorem small_prime_interval {p y r : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p < 23)
    (hpy : p ≤ y) (hy : y < smallM p) (hr : r < smallR p) :
    2 * y.primeCounting + r ≤ (p * y).primeCounting + (p - 1).primeCounting := by
  have hmain := smallPrimeCount_certificate hp hlo hhi hpy hy
  have hnum : smallR p - 1 ≤ (p - 1).primeCounting + (if p = 5 then 1 else 0) := by
    rcases small_odd_prime_cases hp hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  omega

/-! ### The exceptional scale three -/

private theorem sifted_empty_card (x : ℕ) : (sifted ∅ x).card = x := by
  have h : sifted ∅ x = Icc 1 x := by simp [sifted]
  simp [h]

private def lowThree (oddOnly : Bool) (x : ℕ) : ℤ :=
  (x : ℤ) - 2 * (↑(x / 3) : ℤ) -
    if oddOnly then (↑(x / 2) : ℤ) - 2 * (↑(x / 6) : ℤ) else 0

private def threeScale (oddOnly : Bool) : ℕ := if oddOnly then 6 else 3

private def threeLowerError (oddOnly : Bool) : ℕ := if oddOnly then 5 else 1

private def threeUpperError (oddOnly : Bool) : ℕ := if oddOnly then 5 else 4

private def threeDifference (T : Finset ℕ) (x : ℕ) : ℤ :=
  ((sifted T x).card : ℤ) - 2 * (sifted T (x / 3)).card

private def oddForbidden (oddOnly : Bool) : Finset ℕ := if oddOnly then {2} else ∅

private theorem threeDifference_singleton_zero (q x : ℕ) (hq : q.Prime) :
    ((sifted {q} x).card : ℤ) = (x : ℤ) - (↑(x / q) : ℤ) := by
  have he := siftCount_insert_add (N := x) (b := 1) (T := ∅) hq (by simp) (by simp)
  simp only [siftCount, Nat.div_one, one_mul, sifted_empty_card, insert_empty_eq] at he
  omega

private theorem threeDifference_oddForbidden (a : Bool) (x : ℕ) :
    threeDifference (oddForbidden a) x = lowThree a x := by
  cases a
  · simp [threeDifference, oddForbidden, lowThree, sifted_empty_card]
  · simp only [threeDifference, oddForbidden, lowThree, ite_true]
    rw [threeDifference_singleton_zero _ _ Nat.prime_two,
      threeDifference_singleton_zero _ _ Nat.prime_two, Nat.div_div_eq_div_mul]
    norm_num
    ring

private theorem threeDifference_insert {T : Finset ℕ} {q x : ℕ} (hq : q.Prime)
    (hT : ∀ r ∈ T, r.Prime) (hqT : q ∉ T) :
    threeDifference (insert q T) x = threeDifference T x - threeDifference T (x / q) := by
  have hx := siftCount_insert_add (N := x) (b := 1) hq hT hqT
  have hx' := siftCount_insert_add (N := x / 3) (b := 1) hq hT hqT
  have he : x / 3 / q = x / q / 3 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 3]
  simp only [siftCount, Nat.div_one, one_mul, he] at hx hx'
  unfold threeDifference
  omega

private theorem lowThree_nonneg (a : Bool) (x : ℕ) : 0 ≤ lowThree a x := by
  cases a <;> simp [lowThree] <;> omega

private theorem lowThree_error (a : Bool) (x d : ℕ) (hd : 0 < d) :
    -(threeLowerError a : ℤ) * d ≤
        (threeScale a : ℤ) * (d : ℤ) * lowThree a (x / d) - x ∧
      (threeScale a : ℤ) * (d : ℤ) * lowThree a (x / d) - x ≤
        (threeUpperError a : ℤ) * d := by
  let z := x / d
  let t := x % d
  have h₀ : (t : ℤ) + (d : ℤ) * (z : ℤ) = (x : ℤ) := by
    exact_mod_cast Nat.mod_add_div x d
  have h₁ : (0 : ℤ) ≤ t := Int.natCast_nonneg _
  have h₂ : (t : ℤ) ≤ d := by exact_mod_cast (Nat.mod_lt x hd).le
  have h₃ : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  cases a
  · have ha : (0 : ℤ) ≤ 3 * lowThree false z - z ∧ 3 * lowThree false z - z ≤ 4 := by
      simp [lowThree]
      omega
    have h₄ := mul_le_mul_of_nonneg_left ha.1 h₃
    have h₅ := mul_le_mul_of_nonneg_left ha.2 h₃
    change -(1 : ℤ) * d ≤ 3 * (d : ℤ) * lowThree false z - x ∧
      3 * (d : ℤ) * lowThree false z - x ≤ 4 * d
    constructor <;> nlinarith only [h₀, h₁, h₂, h₄, h₅]
  · have ha : (-4 : ℤ) ≤ 6 * lowThree true z - z ∧ 6 * lowThree true z - z ≤ 5 := by
      simp [lowThree]
      omega
    have h₄ := mul_le_mul_of_nonneg_left ha.1 h₃
    have h₅ := mul_le_mul_of_nonneg_left ha.2 h₃
    change -(5 : ℤ) * d ≤ 6 * (d : ℤ) * lowThree true z - x ∧
      6 * (d : ℤ) * lowThree true z - x ≤ 5 * d
    constructor <;> nlinarith only [h₀, h₁, h₂, h₄, h₅]

private theorem threeScale_pos (a : Bool) : 0 < (threeScale a : ℤ) := by
  cases a <;> decide

private theorem lowThree_one_forbidden {a : Bool} {x q : ℕ} (hq : q.Prime) (hq₃ : 3 < q)
    (hx : if a then q ≤ x else q ≤ 2 * x + 1) : 0 ≤ lowThree a x - lowThree a (x / q) := by
  have hq₅ : 5 ≤ q := by
    by_contra! h
    have : q = 4 := by omega
    subst q
    exact (by decide : ¬ Nat.Prime 4) hq
  have hqI : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hqp : (0 : ℤ) < (threeScale a : ℤ) * q := mul_pos (threeScale_pos a) hqI
  by_cases hscale : ((threeLowerError a + threeUpperError a) : ℕ) * q ≤ x * (q - 1)
  · have hla := (lowThree_error a x 1 (by decide)).1
    have hua := (lowThree_error a x q hq.pos).2
    simp only [Nat.div_one, Nat.cast_one, mul_one] at hla
    have hla' := mul_le_mul_of_nonneg_right hla hqI.le
    have hr : (↑((threeLowerError a + threeUpperError a) * q) : ℤ) ≤
        ↑(x * (q - 1)) := by exact_mod_cast hscale
    simp only [Nat.cast_mul, Nat.cast_add, Int.ofNat_sub hq.one_le, Nat.cast_one] at hr
    apply nonneg_of_mul_nonneg_right _ hqp
    nlinarith only [hla', hua, hr]
  · have hxsmall : x ≤ 12 := by
      have hq₅' : (5 : ℤ) ≤ q := by exact_mod_cast hq₅
      have hxs : (↑(x * (q - 1)) : ℤ) < ↑((threeLowerError a + threeUpperError a) * q) := by
        exact_mod_cast lt_of_not_ge hscale
      by_contra! hh
      have hh' : (13 : ℤ) ≤ x := by exact_mod_cast hh
      have hmul := mul_nonneg (show 0 ≤ (x : ℤ) - 13 by omega) (show 0 ≤ (q : ℤ) - 1 by omega)
      cases a <;> simp [threeLowerError, threeUpperError, Int.ofNat_sub hq.one_le] at hxs <;>
        nlinarith only [hxs, hmul, hq₅']
    have hqsmall : q ≤ 25 := by cases a <;> simp at hx <;> omega
    have hc : ∀ (a : Bool) (x : Fin 13) (q : Fin 26), (q.val).Prime → 3 < q.val →
        (if a then q.val ≤ x.val else q.val ≤ 2 * x.val + 1) →
          0 ≤ lowThree a x.val - lowThree a (x.val / q.val) := by decide +kernel
    exact hc a ⟨x, by omega⟩ ⟨q, by omega⟩ hq hq₃ hx

private theorem lowThree_two_forbidden {a : Bool} {x q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q < r) (hq₃ : 3 < q) (hx : if a then q * r ≤ x else q * r ≤ 2 * x + 1) :
    0 ≤ lowThree a x - lowThree a (x / q) - lowThree a (x / r) + lowThree a (x / (q * r)) := by
  have hq₅ : 5 ≤ q := by
    by_contra! h
    have : q = 4 := by omega
    subst q
    exact (by decide : ¬ Nat.Prime 4) hq
  have hr₇ : 7 ≤ r := by
    by_contra! h
    have : r = 6 := by omega
    subst r
    exact (by decide : ¬ Nat.Prime 6) hr
  have hqI : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hrI : (0 : ℤ) < r := by exact_mod_cast hr.pos
  have hpI : (0 : ℤ) < (q : ℤ) * r := mul_pos hqI hrI
  have hscale : 2 * (threeLowerError a + threeUpperError a) * (q * r) ≤
      x * ((q - 1) * (r - 1)) := by
    have hab : 24 ≤ (q - 1) * (r - 1) :=
      Nat.mul_le_mul (by omega : 4 ≤ q - 1) (by omega : 6 ≤ r - 1)
    have hab' : (q - 1) * (r - 1) ≤ q * r := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    cases a
    · have he : q * r ≤ 2 * x + 1 := hx
      have hc : (q * r) * ((q - 1) * (r - 1)) ≤
          2 * (x * ((q - 1) * (r - 1))) + (q - 1) * (r - 1) := calc
        _ ≤ (2 * x + 1) * ((q - 1) * (r - 1)) := Nat.mul_le_mul_right _ he
        _ = _ := by ring
      have hc' : 24 * (q * r) ≤ (q * r) * ((q - 1) * (r - 1)) := by
        simpa only [Nat.mul_comm 24] using Nat.mul_le_mul_left (q * r) hab
      change 10 * (q * r) ≤ x * ((q - 1) * (r - 1))
      omega
    · have he : q * r ≤ x := hx
      change 20 * (q * r) ≤ x * ((q - 1) * (r - 1))
      simpa [Nat.mul_comm] using Nat.mul_le_mul he (hab.trans' (by decide : 20 ≤ 24))
  have hla := (lowThree_error a x 1 (by decide)).1
  simp only [Nat.div_one, Nat.cast_one, mul_one] at hla
  have h₀ := mul_le_mul_of_nonneg_right hla hpI.le
  have h₁ := mul_le_mul_of_nonneg_right (lowThree_error a x q hq.pos).2 hrI.le
  have h₂ := mul_le_mul_of_nonneg_right (lowThree_error a x r hr.pos).2 hqI.le
  have h₃ := (lowThree_error a x (q * r) (Nat.mul_pos hq.pos hr.pos)).1
  have hs : (↑(2 * (threeLowerError a + threeUpperError a) * (q * r)) : ℤ) ≤
      ↑(x * ((q - 1) * (r - 1))) := by exact_mod_cast hscale
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Int.ofNat_sub hq.one_le,
    Int.ofNat_sub hr.one_le, Nat.cast_one] at hs
  simp only [Nat.cast_mul] at h₃
  apply nonneg_of_mul_nonneg_right _ (mul_pos (threeScale_pos a) hpI)
  nlinarith only [h₀, h₁, h₂, h₃, hs]

private theorem sifted_growth_three_few {T : Finset ℕ} {a : Bool} {Y : ℕ}
    (hT : ∀ q ∈ T, 3 < q ∧ q.Prime) (hcard : T.card ≤ 2)
    (hY : if a then supportProduct T ≤ Y else supportProduct T ≤ 2 * Y + 1) :
    2 * (sifted (oddForbidden a ∪ T) (Y / 3)).card ≤ (sifted (oddForbidden a ∪ T) Y).card := by
  have hP (q) (hq : q ∈ oddForbidden a) : q.Prime := by
    cases a
    · simp [oddForbidden] at hq
    · have he : q = 2 := by simpa [oddForbidden] using hq
      exact he ▸ Nat.prime_two
  have hnot (q) (hq : 3 < q) : q ∉ oddForbidden a := by
    cases a <;> simp [oddForbidden]
    omega
  suffices h : 0 ≤ threeDifference (oddForbidden a ∪ T) Y by
    unfold threeDifference at h
    omega
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa [threeDifference_oddForbidden] using lowThree_nonneg a Y
  by_cases hle : T.card ≤ 1
  · have hcs : T.card = 1 := by have := card_pos.mpr hne; omega
    obtain ⟨q, rfl⟩ := card_eq_one.mp hcs
    obtain ⟨hq₃, hq⟩ := hT q (mem_singleton_self _)
    have hY' : if a then q ≤ Y else q ≤ 2 * Y + 1 := by simpa [supportProduct] using hY
    rw [union_singleton, threeDifference_insert hq hP (hnot q hq₃),
      threeDifference_oddForbidden, threeDifference_oddForbidden]
    exact lowThree_one_forbidden hq hq₃ hY'
  · have hcs : T.card = 2 := by omega
    obtain ⟨q₀, r₀, hne₀, he₀⟩ := card_eq_two.mp hcs
    obtain ⟨q, r, hlt, rfl⟩ : ∃ q r : ℕ, q < r ∧ T = {q, r} := by
      rcases lt_or_gt_of_ne hne₀ with he | he
      · exact ⟨q₀, r₀, he, he₀⟩
      · exact ⟨r₀, q₀, he, he₀.trans (pair_comm _ _)⟩
    have hqr := hlt.ne
    obtain ⟨hq₃, hq⟩ := hT q (by simp)
    obtain ⟨hr₃, hr⟩ := hT r (by simp)
    have hY' : if a then q * r ≤ Y else q * r ≤ 2 * Y + 1 := by
      simpa [supportProduct, hqr] using hY
    have hR (z) (hz : z ∈ insert r (oddForbidden a)) : z.Prime := by
      rcases mem_insert.mp hz with he | hz
      · exact he ▸ hr
      · exact hP z hz
    have hn : q ∉ insert r (oddForbidden a) := by simp [hqr, hnot q hq₃]
    rw [union_insert, union_singleton, threeDifference_insert hq hR hn,
      threeDifference_insert hr hP (hnot r hr₃), threeDifference_insert hr hP (hnot r hr₃),
      threeDifference_oddForbidden, threeDifference_oddForbidden, threeDifference_oddForbidden,
      threeDifference_oddForbidden, Nat.div_div_eq_div_mul]
    have h := lowThree_two_forbidden hq hr hlt hq₃ hY'
    omega

private theorem at_least_five {p : ℕ} (hp : p.Prime) (h : 3 < p) : 5 ≤ p := by
  by_contra! h'
  have : p = 4 := by omega
  subst p
  exact (by decide : ¬ Nat.Prime 4) hp

private theorem three_many_bound {T : Finset ℕ} (hT : ∀ q ∈ T, 3 < q ∧ q.Prime)
    (hcard : 3 ≤ T.card) : 3 * 2 ^ T.card * supportProduct (smallPrimes 3) ≤
      predecessorProduct T := by
  have hex : ∃ q ∈ T, 11 ≤ q := by
    by_contra! hall
    have hsub : T ⊆ ({5, 7} : Finset ℕ) := by
      intro q hq
      obtain ⟨hq₃, hqp⟩ := hT q hq
      have hq₁₁ := hall q hq
      interval_cases q <;> first | decide | norm_num at hqp
    have hc := card_le_card hsub
    have htwo : ({5, 7} : Finset ℕ).card = 2 := by decide
    omega
  obtain ⟨q, hq, hq₁₁⟩ := hex
  let V := T.erase q
  have hV : V.card + 1 = T.card := card_erase_add_one hq
  have h2 : 2 ≤ V.card := by omega
  have hVprod : 4 ^ V.card ≤ predecessorProduct V := by
    apply power_le_predecessorProduct
    intro z hz
    obtain ⟨hz₃, hzp⟩ := hT z (mem_of_mem_erase hz)
    have h₅ := at_least_five hzp hz₃
    omega
  have hTprod : predecessorProduct V * (q - 1) = predecessorProduct T := prod_erase_mul _ _ hq
  have h4 : 4 ≤ 2 ^ V.card := (show 4 = (2 : ℕ) ^ 2 by decide) ▸
    Nat.pow_le_pow_right (by decide : 0 < 2) h2
  have haux : 36 ≤ 2 ^ V.card * (q - 1) :=
    (show 36 ≤ 4 * 10 by decide).trans (Nat.mul_le_mul h4 (by omega))
  rw [← hV, pow_succ, ← hTprod, show supportProduct (smallPrimes 3) = 6 by decide]
  calc
    _ = 2 ^ V.card * 36 := by ring
    _ ≤ 2 ^ V.card * (2 ^ V.card * (q - 1)) := Nat.mul_le_mul_left _ haux
    _ = 4 ^ V.card * (q - 1) := by rw [← mul_assoc, ← mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hVprod

private theorem outside_three_growth {N b : ℕ} {T₁ T₂ H : Finset ℕ}
    (hN : 0 < N) (hb : 0 < b) (h₁ : T₁ ⊆ smallPrimes 2)
    (h₂ : ∀ q ∈ T₂, 3 < q ∧ q.Prime) (hd : Disjoint T₁ T₂)
    (heq : b * 3 * supportProduct (T₁ ∪ T₂) = supportProduct (smallPrimes 3) * supportProduct H)
    (hdiv : supportProduct H ∣ N) :
    2 * siftCount (T₁ ∪ T₂) N (b * 3) ≤ siftCount (T₁ ∪ T₂) N b := by
  by_cases hlarge : 3 ≤ T₂.card
  · exact siftCount_outside_large_density hN hb (by decide)
      (fun q hq ↦ (mem_smallPrimes.mp (h₁ hq)).2) (fun q hq ↦ (h₂ q hq).2) hd heq hdiv
      (by simpa using three_many_bound h₂ hlarge)
  have hfew : T₂.card ≤ 2 := by omega
  have hcases : T₁ = oddForbidden false ∨ T₁ = oddForbidden true := by
    have hs : T₁ ⊆ ({2} : Finset ℕ) := by
      simpa only [show smallPrimes 2 = ({2} : Finset ℕ) by decide] using h₁
    rcases T₁.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · exact Or.inl rfl
    · have he : q = 2 := mem_singleton.mp (hs hq)
      have hq' : 2 ∈ T₁ := he ▸ hq
      exact Or.inr (Subset.antisymm hs (singleton_subset_iff.mpr hq'))
  obtain ⟨a, rfl⟩ : ∃ a : Bool, T₁ = oddForbidden a := by
    rcases hcases with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let Y := N / b
  have hprod : supportProduct H ≤ N := Nat.le_of_dvd hN hdiv
  have hR : supportProduct (oddForbidden a ∪ T₂) =
      supportProduct (oddForbidden a) * supportProduct T₂ :=
    prod_union hd
  rw [hR, show supportProduct (smallPrimes 3) = 6 by decide] at heq
  have hY : if a then supportProduct T₂ ≤ Y else supportProduct T₂ ≤ 2 * Y + 1 := by
    cases a
    · change supportProduct T₂ ≤ 2 * Y + 1
      have he : supportProduct (oddForbidden false) = 1 := by decide
      rw [he, one_mul] at heq
      have hm : b * supportProduct T₂ ≤ 2 * N := by nlinarith only [heq, hprod]
      have hx := Nat.mod_add_div N b
      change N % b + b * Y = N at hx
      by_contra! hno
      have hcontra := Nat.mul_le_mul_left b (show 2 * Y + 2 ≤ supportProduct T₂ by omega)
      have hr := Nat.mod_lt N hb
      nlinarith only [hm, hx, hcontra, hr]
    · change supportProduct T₂ ≤ N / b
      have he : supportProduct (oddForbidden true) = 2 := by decide
      rw [he] at heq
      have hm : b * supportProduct T₂ ≤ N := by nlinarith only [heq, hprod]
      exact (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hm)
  have h := sifted_growth_three_few h₂ hfew hY
  simpa only [siftCount, ← Nat.div_div_eq_div_mul, Y] using h

private theorem smallPrimes_insert_self {p : ℕ} (hp : p.Prime) :
    smallPrimes p = insert p (smallPrimes (p - 1)) := by
  ext q
  simp only [mem_smallPrimes, mem_insert]
  by_cases h : q = p
  · subst q
    simp [hp]
  · have hle : q ≤ p ↔ q ≤ p - 1 := by omega
    simp [h, hle]

private theorem outside_slice_doubles {N p : ℕ} (hN : 2 ≤ N) (hp : p.Prime) (hp₂ : 2 < p)
    (hpQ : p ∉ N.primeFactors) (s : Finset ℕ) (hs : s ⊆ outsideBase N (p - 1)) :
    2 * (highSlice (outsideBase N (p - 1)) s N p).card ≤
      (Slice (outsideBase N (p - 1)) s N).card := by
  let D := outsideBase N (p - 1)
  let P₀ := smallPrimes (p - 1)
  let H := upperQ N p
  let T₁ := P₀ \ s
  let T₂ := H \ s
  let b := supportProduct s
  have hD : D = P₀ ∪ H := outsideBase_split hpQ
  have hT : D \ s = T₁ ∪ T₂ := by
    rw [hD]
    ext q
    simp only [T₁, T₂, mem_union, mem_sdiff]
    tauto
  have hH : ∀ q ∈ H, p < q ∧ q.Prime := by
    intro q hq
    exact ⟨(mem_filter.mp hq).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1⟩
  have h₁ : T₁ ⊆ P₀ := sdiff_subset
  have h₂ : ∀ q ∈ T₂, p < q ∧ q.Prime := fun q hq ↦ hH q (mem_sdiff.mp hq).1
  have hprime₁ : ∀ q ∈ T₁, q.Prime := fun q hq ↦ (mem_smallPrimes.mp (h₁ hq)).2
  have hprime₂ : ∀ q ∈ T₂, q.Prime := fun q hq ↦ (h₂ q hq).2
  have hprimeT : ∀ q ∈ T₁ ∪ T₂, q.Prime := fun q hq ↦
    (mem_union.mp hq).elim (hprime₁ q) (hprime₂ q)
  have hdp : ∀ q ∈ D, q.Prime := fun q hq ↦
    (mem_union.mp (hD ▸ hq)).elim (fun h ↦ (mem_smallPrimes.mp h).2) (fun h ↦ (hH q h).2)
  have hpD : p ∉ D := by
    rw [hD]
    intro h
    rcases mem_union.mp h with h | h
    · have := (mem_smallPrimes.mp h).1
      omega
    · exact (hH p h).1.false
  have hb : 0 < b := supportProduct_pos fun q hq ↦ hdp q (hs hq)
  have hdisj : Disjoint (smallPrimes p) H := by
    rw [disjoint_left]
    exact fun q hqp hqH ↦ (not_le_of_gt (hH q hqH).1) (mem_smallPrimes.mp hqp).1
  have hd : Disjoint T₁ T₂ := hdisj.mono
    (h₁.trans (smallPrimes_mono (Nat.sub_le _ _))) sdiff_subset
  have hstrip : insert p D = smallPrimes p ∪ H := by
    rw [hD, smallPrimes_insert_self hp, insert_union]
  have hprod : b * p * supportProduct (T₁ ∪ T₂) =
      supportProduct (smallPrimes p) * supportProduct H := by
    have hd₀ : Disjoint (D \ s) s := disjoint_sdiff.symm
    have hp₀ : supportProduct (D \ s) * b = supportProduct D := by
      change (∏ q ∈ D \ s, q) * (∏ q ∈ s, q) = ∏ q ∈ D, q
      rw [← prod_union hd₀, sdiff_union_of_subset hs]
    have hp₁ : supportProduct (insert p D) = p * supportProduct D := prod_insert hpD
    have hp₂' : supportProduct (smallPrimes p ∪ H) =
        supportProduct (smallPrimes p) * supportProduct H := prod_union hdisj
    rw [← hT, ← hp₂', ← hstrip, hp₁, ← hp₀]
    ac_rfl
  have hdiv : supportProduct H ∣ N := supportProduct_dvd (filter_subset _ _)
  have hN₀ : 0 < N := by omega
  have he := card_slice_eq_sift (N := N) hdp hs
  have hf := card_highSlice_eq_sift (N := N) hdp hs hp hpD
  change 2 * (highSlice D s N p).card ≤ (Slice D s N).card
  rw [he, hf, hT]
  by_cases h3 : p = 3
  · subst p
    exact outside_three_growth hN₀ hb h₁ h₂ hd hprod hdiv
  have hp₅ : 5 ≤ p := at_least_five hp (by omega)
  have hpow : p ^ T₂.card ≤ predecessorProduct T₂ :=
    power_le_predecessorProduct fun q hq ↦ by have := (h₂ q hq).1; omega
  by_cases hbig : 23 ≤ p
  · let m := (smallPrimes p).card
    by_cases hr : 2 * m ≤ T₂.card
    · apply siftCount_outside_large_density hN₀ hb hp.two_le hprime₁ hprime₂ hd hprod hdiv
      have hprods : supportProduct (smallPrimes p) ≤ p ^ m := by
        rw [← prod_const]
        exact prod_le_prod fun q hq ↦ (mem_smallPrimes.mp hq).1
      exact (Nat.mul_le_mul_left _ hprods).trans
        ((power_bound_many_large hp₅ hr).trans (Nat.mul_le_mul_left _ hpow))
    · apply siftCount_doubles_of_sifted_growth hb hp.pos
      refine outside_sifted_growth_of_intervals (M := N / (b * p)) hp h₁ h₂ ?_ _ le_rfl
      intro y hy _
      have hcard : m = (p - 1).primeCounting + 1 := by
        dsimp [m]
        rw [smallPrimes_insert_self hp, card_insert_of_notMem, smallPrimes_eq_primesLE,
          Nat.primesLE_card_eq_primeCounting]
        intro h
        have := (mem_smallPrimes.mp h).1
        omega
      have hm : m ≤ y.primeCounting := by
        simpa [m, smallPrimes_eq_primesLE, Nat.primesLE_card_eq_primeCounting] using
          card_le_card (smallPrimes_mono hy)
      have hg := (primeCount_mul_23 (hbig.trans hy)).trans
        (Nat.monotone_primeCounting (Nat.mul_le_mul_right y hbig))
      omega
  · have hp₂₃ : p < 23 := by omega
    by_cases hr : smallR p ≤ T₂.card
    · exact siftCount_outside_large_density hN₀ hb hp.two_le hprime₁ hprime₂ hd hprod hdiv
        ((smallR_large_enough hp hp₅ hp₂₃ hr).trans (Nat.mul_le_mul_left _ hpow))
    have hrs : T₂.card < smallR p := by omega
    by_cases hM : smallM p ≤ N / (b * p)
    · exact siftCount_doubles_of_ratio hp.two_le hb hprimeT
        (small_forbidden_ratio hp₅ hp₂₃ h₁ h₂ hd (smallR_card_le_six hrs)) hM
        (smallM_large_enough hp hp₅ hp₂₃ h₁ hrs hd)
    · apply siftCount_doubles_of_sifted_growth hb hp.pos
      refine outside_sifted_growth_of_intervals (M := N / (b * p)) hp h₁ h₂ ?_ _ le_rfl
      intro y hy hyM
      exact small_prime_interval hp hp₅ hp₂₃ hy (by omega) hrs

/-- Erdős Problem 534 (the upper bound). For every `N ≥ 2` there is one prime factor `q` of `N`
such that every subset of `[1, N]` containing `N` with pairwise nontrivial gcd has cardinality
at most that of the union of the multiples in `[1, N]` of the product of the prime factors of `N`
through `q` and of `2 * p` for each prime factor `p` through `q`.

This is the `Q = N.primeFactors` case of Ahlswede and Khachatrian, *Sets of integers with
pairwise common divisor and a factor from a specified set of primes*, Acta Arith. 75 (1996),
no. 3, 259–276, Theorem 1 (p. 260). The proof compresses prime supports, removes unnecessary
prime coordinates by counting their fibers, and then bounds the remaining family by a prime prefix.
-/
theorem pairwiseCommonFactorMaxSize_holds : pairwiseCommonFactorMaxSize := by
  intro N hN
  by_cases he : 2 ∣ N
  · exact even_case hN he
  by_cases hsingle : ∃ q, N.primeFactors = {q}
  · obtain ⟨q, hq⟩ := hsingle
    exact singleton_case hN hq
  have hodd : 2 ∉ N.primeFactors := fun h ↦ he (Nat.dvd_of_mem_primeFactors h)
  obtain ⟨F, hF⟩ := exists_optimal N N.primeFactors (outsideBase N N)
  have hsingleton : IsPairwiseNonCoprimeWithTop N {N} := by
    refine ⟨?_, mem_singleton_self _, ?_⟩
    · intro a ha
      have : a = N := mem_singleton.mp ha
      subst a
      exact mem_Icc.mpr ⟨by omega, le_rfl⟩
    · intro a ha b hb hab
      exact (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  have hFpos : 0 < weight N (outsideBase N N) F := by
    have hsmall := actualFamily_card_le hsingleton
    have hle := hF.2 _ (actualFamily_admissible hN hsingleton)
    exact (show 0 < ({N} : Finset ℕ).card by simp).trans_le (hsmall.trans hle)
  obtain ⟨G, hG, hFG⟩ := prune_outside (fun p ↦ outside_slice_doubles (p := p) hN) N hN hF.1
  rw [← insideBase_bound N] at hG hFG
  obtain ⟨q, hq, hGq⟩ := prune_inside hodd (fun p ↦ inside_slice_doubles (p := p) hN hodd)
    N hG (hFpos.trans_le hFG)
  refine ⟨q, hq, fun A hA ↦ ?_⟩
  exact (actualFamily_card_le hA).trans ((hF.2 _ (actualFamily_admissible hN hA)).trans
    (hFG.trans hGq))
end MathlibExt.NumberTheory.PairwiseCommonFactorSetErdosProblem534Wanted

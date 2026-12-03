/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Excess of exact additive complements

Sárközy and Szemerédi resolved the Erdős–Danzer problem; see their *On a problem in additive
number theory*, Acta Math. Hungar. 64 (1994), 237–245, and Fang–Chen,
[*On additive complements*](https://doi.org/10.1090/S0002-9939-10-10205-6).
This proof uses the discrete reflected-convolution argument in Z. Zhang,
[*A sharp bound for additive complements*](https://arxiv.org/abs/2610.29963v1), §§2–5.
A cofinal excess bound would force uniqueness of large sums and long gaps. Reflection transfers
one such gap to the other set, and convolution then forces incompatible prefix counts.
The theorem here states only the exact-complement conclusion, not Zhang's sharp threshold.

See [T. F. Bloom, *Erdős Problems*, Problem 785](https://www.erdosproblems.com/785).
The problem is recorded in UnsolvedMath as UM-30007033 (`EP-785`), dataset
ulamai/UnsolvedMath v1.8.0. An [earlier Lean formalization](https://github.com/Woett/Lean-files/blob/64f0ff5a89f7e1deaff80f2af07d42e1649cd569/ErdosProblem785.lean#L2266), obtained with Aristotle and linked from Formal Conjectures' `ErdosProblems/785.lean`, follows Ruzsa's argument instead. This module does not import that development.
-/

open Filter
open scoped BigOperators

namespace MathlibExt.NumberTheory.ExactAdditiveComplementsErdosProblem785Wanted

noncomputable section

open Classical in
private def initialSegment (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (· ∈ A)

private theorem mem_prefix {A : Set ℕ} {a n : ℕ} :
    a ∈ initialSegment A n ↔ a ∈ A ∧ a ≤ n := by
  classical
  simp [initialSegment, and_comm]

private theorem prefix_mono (A : Set ℕ) : Monotone (initialSegment A) := by
  intro m n h a ha
  obtain ⟨hA, hm⟩ := mem_prefix.mp ha
  exact mem_prefix.mpr ⟨hA, hm.trans h⟩

private theorem prefix_card_ge (A : Set ℕ) (hA : A.Infinite) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k ≤ (initialSegment A n).card := by
  classical
  obtain ⟨F, hF, hcard⟩ := hA.exists_subset_card_eq k
  refine eventually_atTop.mpr ⟨F.sup id, fun n hn ↦ ?_⟩
  rw [← hcard]
  exact Finset.card_le_card fun a ha ↦
    mem_prefix.mpr ⟨hF ha, (Finset.le_sup (f := id) ha).trans hn⟩

open Classical in
private theorem prefix_eq_filter_Icc {A : Set ℕ} (h0 : 0 ∉ A) (n : ℕ) :
    initialSegment A n = (Finset.Icc 1 n).filter (fun x ↦ x ∈ A) := by
  classical
  ext a
  rw [mem_prefix, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (fun h ↦ h0 (h ▸ ha)), hn⟩, ha⟩
  · rintro ⟨⟨_, hn⟩, ha⟩
    exact ⟨ha, hn⟩

private def representations (A B : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((initialSegment A n ×ˢ initialSegment B n)).filter (fun p ↦ p.1 + p.2 = n)

private theorem mem_representations {A B : Set ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ representations A B n ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n := by
  rw [representations, Finset.mem_filter, Finset.mem_product, mem_prefix, mem_prefix]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, h⟩
    exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩, h⟩

private theorem card_representations_pos {A B : Set ℕ} {n : ℕ}
    (h : ∃ a ∈ A, ∃ b ∈ B, a + b = n) : 0 < (representations A B n).card := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  exact Finset.card_pos.mpr ⟨(a, b), mem_representations.mpr ⟨ha, hb, h⟩⟩

private theorem unique_of_card_representations_one {A B : Set ℕ} {n : ℕ}
    (h : (representations A B n).card = 1) :
    ∃! a : ℕ, a ∈ A ∧ a ≤ n ∧ n - a ∈ B := by
  obtain ⟨⟨a, b⟩, hab, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp h
  obtain ⟨ha, hb, hsum⟩ := mem_representations.mp hab
  change a + b = n at hsum
  have hsub : n - a = b := by omega
  refine ⟨a, ⟨ha, by omega, hsub.symm ▸ hb⟩, ?_⟩
  intro q hq
  have hmem : (q, n - q) ∈ representations A B n :=
    mem_representations.mpr ⟨hq.1, hq.2.2, by have := hq.2.1; omega⟩
  exact congrArg Prod.fst (huniq (q, n - q) hmem)

private def boundedPairs (A B : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((initialSegment A n ×ˢ initialSegment B n)).filter (fun p ↦ p.1 + p.2 ≤ n)

private def overflow (A B : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((initialSegment A n ×ˢ initialSegment B n)).filter (fun p ↦ n < p.1 + p.2)

private theorem mem_overflow {A B : Set ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ overflow A B n ↔
      (p.1 ∈ A ∧ p.1 ≤ n) ∧ (p.2 ∈ B ∧ p.2 ≤ n) ∧ n < p.1 + p.2 := by
  rw [overflow, Finset.mem_filter, Finset.mem_product, mem_prefix, mem_prefix]
  tauto

private theorem boundedPairs_filter_eq {A B : Set ℕ} {n m : ℕ} (hm : m ≤ n) :
    (boundedPairs A B n).filter (fun p ↦ p.1 + p.2 = m) = representations A B m := by
  ext p
  rw [boundedPairs, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
    mem_prefix, mem_prefix, mem_representations]
  constructor
  · rintro ⟨⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, _⟩, h⟩
    exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩, by omega⟩, h⟩

private theorem card_partition (A B : Set ℕ) (n : ℕ) :
    (initialSegment A n).card * (initialSegment B n).card =
      (∑ m ∈ Finset.range (n + 1), (representations A B m).card) + (overflow A B n).card := by
  classical
  let F := Finset.range (n + 1)
  have hs : (boundedPairs A B n : Set (ℕ × ℕ)).MapsTo (fun p ↦ p.1 + p.2) F := by
    intro p hp
    change p ∈ boundedPairs A B n at hp
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.mem_filter.mp (show p ∈
      ((initialSegment A n ×ˢ initialSegment B n)).filter (fun q : ℕ × ℕ ↦ q.1 + q.2 ≤ n)
        from hp)).2
  have he := Finset.card_eq_sum_card_fiberwise hs
  have hsums : (boundedPairs A B n).card =
      ∑ m ∈ F, (representations A B m).card := he.trans (Finset.sum_congr rfl fun m hm ↦ by
        rw [boundedPairs_filter_eq (Nat.le_of_lt_succ (Finset.mem_range.mp hm))])
  rw [← Finset.card_product, ← hsums]
  have disj : Disjoint (boundedPairs A B n) (overflow A B n) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hle := (Finset.mem_filter.mp (show p ∈
      ((initialSegment A n ×ˢ initialSegment B n)).filter (fun q : ℕ × ℕ ↦ q.1 + q.2 ≤ n)
        from hp)).2
    exact (not_lt.mpr hle) (mem_overflow.mp hq).2.2
  have hunion : boundedPairs A B n ∪ overflow A B n =
      (initialSegment A n ×ˢ initialSegment B n) := by
    ext p
    simp only [Finset.mem_union, boundedPairs, overflow, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      by_cases h : p.1 + p.2 ≤ n
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, lt_of_not_ge h⟩
  rw [← hunion, Finset.card_union_of_disjoint disj]

private def excessReps (A B : Set ℕ) (N endIndex : ℕ) : ℕ :=
  ∑ m ∈ Finset.range endIndex, if N ≤ m then (representations A B m).card - 1 else 0

private theorem excessReps_mono (A B : Set ℕ) (N : ℕ) :
    Monotone (excessReps A B N) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [excessReps, Finset.sum_range_succ]
  exact Nat.le_add_right _ _

private theorem prefix_product_lower (A B : Set ℕ) (N n : ℕ)
    (cover : ∀ m ≥ N, ∃ a ∈ A, ∃ b ∈ B, a + b = m) :
    n + 1 - N + excessReps A B N (n + 1) + (overflow A B n).card ≤
      (initialSegment A n).card * (initialSegment B n).card := by
  classical
  have hinterval : (Finset.range (n + 1)).filter (fun m : ℕ ↦ N ≤ m) =
      Finset.Ico N (n + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  have hcount : (∑ m ∈ Finset.range (n + 1), if N ≤ m then (1 : ℕ) else 0) =
      n + 1 - N := by
    rw [← Finset.sum_filter, hinterval, ← Finset.card_eq_sum_ones, Nat.card_Ico]
  have hsum : n + 1 - N + excessReps A B N (n + 1) ≤
      ∑ m ∈ Finset.range (n + 1), (representations A B m).card := by
    rw [← hcount]
    unfold excessReps
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    by_cases hm : N ≤ m
    · simp only [ite_eq_left hm]
      have hr := card_representations_pos (cover m hm)
      omega
    · simp [hm]
  rw [card_partition]
  exact Nat.add_le_add_right hsum _

private theorem overflow_card_le (A B : Set ℕ) {N K n : ℕ}
    (cover : ∀ m ≥ N, ∃ a ∈ A, ∃ b ∈ B, a + b = m)
    (hbound : (initialSegment A n).card * (initialSegment B n).card ≤ n + K) :
    (overflow A B n).card ≤ K + N := by
  have h := prefix_product_lower A B N n cover
  omega

private theorem eventually_unique_of_cofinal_excess_bound (A B : Set ℕ) {N K : ℕ}
    (cover : ∀ m ≥ N, ∃ a ∈ A, ∃ b ∈ B, a + b = m)
    (cofinal : ∀ n, ∃ m ≥ n, (initialSegment A m).card * (initialSegment B m).card ≤ m + K) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∃! a : ℕ, a ∈ A ∧ a ≤ n ∧ n - a ∈ B := by
  classical
  let M := excessReps A B N
  have hmono : Monotone M := excessReps_mono A B N
  have hbound (n : ℕ) : M n ≤ K + N := by
    obtain ⟨m, hnm, hm⟩ := cofinal n
    have hdeep : M n ≤ M (m + 1) := hmono (by omega)
    have h := prefix_product_lower A B N m cover
    change m + 1 - N + M (m + 1) + _ ≤ _ at h
    omega
  let F := (Finset.range (K + N + 1)).filter (fun j : ℕ ↦ ∃ n, M n = j)
  have hmem (n : ℕ) : M n ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound n)), ⟨n, rfl⟩⟩
  have hF : F.Nonempty := ⟨M 0, hmem 0⟩
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (F.max'_mem hF)).2
  let N₀ := max (j + 1) (max N 1)
  refine ⟨N₀, by dsimp [N₀]; omega, fun n hn ↦ ?_⟩
  have hnj : j ≤ n := by dsimp [N₀] at hn; omega
  have hNn : N ≤ n := by dsimp [N₀] at hn; omega
  have htop : M (n + 1) ≤ M j := hj ▸ Finset.le_max' F (M (n + 1)) (hmem (n + 1))
  have hEq : M (n + 1) = M n := le_antisymm (htop.trans (hmono hnj)) (hmono (Nat.le_succ n))
  have hstep : M (n + 1) = M n + ((representations A B n).card - 1) := by
    simp only [M, excessReps, Finset.sum_range_succ, ite_eq_left hNn]
  have hr := card_representations_pos (cover n hNn)
  exact unique_of_card_representations_one (by omega)

private theorem upperHalf_product_le_overflow (A B : Set ℕ) (n : ℕ) :
    ((initialSegment A n).card - (initialSegment A (n / 2)).card) *
      ((initialSegment B n).card - (initialSegment B (n / 2)).card) ≤ (overflow A B n).card := by
  classical
  have hA := prefix_mono A (show n / 2 ≤ n by omega)
  have hB := prefix_mono B (show n / 2 ≤ n by omega)
  rw [← Finset.card_sdiff_of_subset hA, ← Finset.card_sdiff_of_subset hB, ← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  obtain ⟨ha, hsmallA⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hb, hsmallB⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨ha, hpa⟩ := mem_prefix.mp ha
  obtain ⟨hb, hpb⟩ := mem_prefix.mp hb
  have hhA : n / 2 < p.1 := lt_of_not_ge (fun h ↦ hsmallA (mem_prefix.mpr ⟨ha, h⟩))
  have hhB : n / 2 < p.2 := lt_of_not_ge (fun h ↦ hsmallB (mem_prefix.mpr ⟨hb, h⟩))
  exact mem_overflow.mpr ⟨⟨ha, hpa⟩, ⟨hb, hpb⟩, by omega⟩

private theorem tail_le_overflow (A B : Set ℕ) {n x : ℕ} (hx : x ∈ A) (hxn : x ≤ n) :
    (initialSegment B n).card - (initialSegment B (n - x)).card ≤ (overflow A B n).card := by
  classical
  let i : ℕ ↪ ℕ × ℕ := ⟨fun b ↦ (x, b), fun _ _ h ↦ congrArg Prod.snd h⟩
  rw [← Finset.card_sdiff_of_subset (prefix_mono B (Nat.sub_le n x))]
  rw [← Finset.card_map i]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hb, hbn⟩ := mem_prefix.mp hb
  have hx' : n - x < b := lt_of_not_ge (fun h ↦ hn (mem_prefix.mpr ⟨hb, h⟩))
  exact mem_overflow.mpr ⟨⟨hx, hxn⟩, ⟨hb, hbn⟩, by change n < x + b; omega⟩

private theorem product_sub_sub_bound {a b a₀ b₀ C : ℕ} (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (hA : a - a₀ ≤ C) (hB : b - b₀ ≤ C) : a * b ≤ a₀ * b₀ + C * a + C * b := by
  have hdecomp : a * b = a₀ * b₀ + a₀ * (b - b₀) + (a - a₀) * b := by
    have ha' : a₀ + (a - a₀) = a := by omega
    have hb' : b₀ + (b - b₀) = b := by omega
    calc
      a * b = (a₀ + (a - a₀)) * b := by rw [ha']
      _ = a₀ * (b₀ + (b - b₀)) + (a - a₀) * b := by rw [hb', add_mul]
      _ = a₀ * b₀ + a₀ * (b - b₀) + (a - a₀) * b := by rw [mul_add]
  rw [hdecomp]
  have ha' : a₀ * (b - b₀) ≤ C * a := by
    rw [mul_comm C a]
    exact (Nat.mul_le_mul_left a₀ hB).trans (Nat.mul_le_mul_right C ha)
  exact Nat.add_le_add (Nat.add_le_add_left ha' _) (Nat.mul_le_mul_right b hA)

private theorem cutoff_loss_small {a b C n : ℕ} (h : a * b ≤ 2 * n)
    (ha : 64 * C ≤ a) (hb : 64 * C ≤ b) : 32 * (C * a) ≤ n ∧ 32 * (C * b) ≤ n := by
  constructor
  · have h1 := (Nat.mul_le_mul_left a hb).trans h
    have hr : a * (64 * C) = 64 * (C * a) := by ring
    rw [hr] at h1
    omega
  · have h1 := (Nat.mul_le_mul_right b ha).trans h
    have hr : (64 * C) * b = 64 * (C * b) := by ring
    rw [hr] at h1
    omega

private theorem upperHalf_empty (A B : Set ℕ) {n C N : ℕ}
    (hN : 32 * N ≤ n) (hpos : 0 < n) (ha : 64 * C ≤ (initialSegment A n).card)
    (hb : 64 * C ≤ (initialSegment B n).card)
    (hlo : n + 1 - N ≤ (initialSegment A n).card * (initialSegment B n).card)
    (hup : (initialSegment A n).card * (initialSegment B n).card ≤ 2 * n)
    (hupHalf : 4 * ((initialSegment A (n / 2)).card * (initialSegment B (n / 2)).card) ≤
      5 * (n / 2))
    (hof : (overflow A B n).card ≤ C) :
    (initialSegment A (n / 2)).card = (initialSegment A n).card ∨
      (initialSegment B (n / 2)).card = (initialSegment B n).card := by
  let a := (initialSegment A n).card
  let b := (initialSegment B n).card
  let a₀ := (initialSegment A (n / 2)).card
  let b₀ := (initialSegment B (n / 2)).card
  change a₀ = a ∨ b₀ = b
  have hA : a₀ ≤ a := Finset.card_le_card (prefix_mono A (by omega))
  have hB : b₀ ≤ b := Finset.card_le_card (prefix_mono B (by omega))
  change 64 * C ≤ a at ha
  change 64 * C ≤ b at hb
  change n + 1 - N ≤ a * b at hlo
  change a * b ≤ 2 * n at hup
  change 4 * (a₀ * b₀) ≤ 5 * (n / 2) at hupHalf
  obtain ⟨haSmall, hbSmall⟩ := cutoff_loss_small hup ha hb
  by_contra H
  obtain ⟨h₁, h₂⟩ := not_or.mp H
  have hupTail : (a - a₀) * (b - b₀) ≤ C := (upperHalf_product_le_overflow A B n).trans hof
  have h₁' : 1 ≤ a - a₀ := by omega
  have h₂' : 1 ≤ b - b₀ := by omega
  have hTa : a - a₀ ≤ C := by
    simpa only [mul_one] using (Nat.mul_le_mul_left (a - a₀) h₂').trans hupTail
  have hTb : b - b₀ ≤ C := by
    simpa only [one_mul] using (Nat.mul_le_mul_right (b - b₀) h₁').trans hupTail
  have hdiff := product_sub_sub_bound hA hB hTa hTb
  omega

private theorem gap_from_empty_half (A B : Set ℕ) {n C N q : ℕ}
    (hAInf : A.Infinite) (hAn : q + 1 ≤ (initialSegment A n).card)
    (hhalf : (initialSegment A (n / 2)).card = (initialSegment A n).card)
    (hN : 32 * N ≤ n) (hq : N ≤ q)
    (hlo : n + 1 - N ≤ (initialSegment A n).card * (initialSegment B n).card)
    (hA : 32 * (C * (initialSegment A n).card) ≤ n)
    (hup : ∀ m ≥ n / 2, 4 * ((initialSegment A m).card * (initialSegment B m).card) ≤ 5 * m)
    (hof : (overflow A B n).card ≤ C) :
    ∃ x y, x ∈ A ∧ y ∈ A ∧ q ≤ x ∧ 3 * x + q ≤ y ∧
      ∀ ⦃a : ℕ⦄, a ∈ A → x < a → y ≤ a := by
  classical
  let F := initialSegment A n
  have hF : F.Nonempty := Finset.card_pos.mp (by dsimp [F]; omega)
  let x := F.max' hF
  have hxF : x ∈ F := F.max'_mem hF
  obtain ⟨hxA, hxn⟩ := mem_prefix.mp hxF
  have hhalfSet : initialSegment A (n / 2) = initialSegment A n :=
    Finset.eq_of_subset_of_card_le (prefix_mono A (by omega)) (ge_of_eq hhalf)
  have hxHalfMem : x ∈ initialSegment A (n / 2) := by rw [hhalfSet]; exact hxF
  have hxhalf : x ≤ n / 2 := (mem_prefix.mp hxHalfMem).2
  have hxq : q ≤ x := by
    have hsub : F ⊆ Finset.range (x + 1) := fun a ha ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F a ha))
    have hcard := Finset.card_le_card hsub
    simp only [F, Finset.card_range] at hcard
    omega
  have hcut : initialSegment A (n - x) = initialSegment A n := by
    apply le_antisymm (prefix_mono A (Nat.sub_le n x))
    exact (le_of_eq hhalfSet.symm).trans (prefix_mono A (by omega))
  have hp : (initialSegment B n).card - (initialSegment B (n - x)).card ≤ C :=
    (tail_le_overflow A B hxA hxn).trans hof
  have hmul := Nat.mul_le_mul_left (initialSegment A n).card
    (show (initialSegment B n).card ≤ (initialSegment B (n - x)).card + C by omega)
  rw [mul_add, mul_comm (initialSegment A n).card C] at hmul
  have hprev := hup (n - x) (by omega)
  rw [hcut] at hprev
  have hx4 : 4 * x ≤ n := by omega
  have hExists := hAInf.exists_gt n
  let y := Nat.find hExists
  obtain ⟨hyA, hyn⟩ := Nat.find_spec hExists
  have hyy : 3 * x + q ≤ y := by omega
  refine ⟨x, y, hxA, hyA, hxq, hyy, fun a ha hxa ↦ ?_⟩
  have ha' : n < a := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.le_max' F a (mem_prefix.mpr ⟨ha, hn⟩))) hxa
  exact Nat.find_min' hExists ⟨ha, ha'⟩

private theorem cofinal_product_bound (A B : Set ℕ)
    (h : ¬ Tendsto
      (fun n : ℕ ↦ ((initialSegment A n).card : ℝ) * (initialSegment B n).card - (n : ℝ))
      atTop atTop) :
    ∃ K : ℕ, ∀ n, ∃ m ≥ n, (initialSegment A m).card * (initialSegment B m).card ≤ m + K := by
  classical
  rw [tendsto_atTop] at h
  obtain ⟨L, hL⟩ := not_forall.mp h
  let K := ⌈L⌉₊
  refine ⟨K, fun n ↦ ?_⟩
  by_contra hn
  apply hL
  filter_upwards [eventually_ge_atTop n] with m hm
  have hr : m + K < (initialSegment A m).card * (initialSegment B m).card :=
    lt_of_not_ge (fun hp ↦ hn ⟨m, hm, hp⟩)
  have hp : (m : ℝ) + K < ((initialSegment A m).card : ℝ) * (initialSegment B m).card := by
    exact_mod_cast hr
  have hK : L ≤ (K : ℝ) := Nat.le_ceil _
  linarith

private theorem eventually_ratio_bound (A B : Set ℕ)
    (h : Tendsto
      (fun n : ℕ ↦ (((initialSegment A n).card : ℝ) * (initialSegment B n).card) / (n : ℝ))
      atTop (nhds 1)) :
    ∃ N : ℕ, ∀ n ≥ N, 8 * ((initialSegment A n).card * (initialSegment B n).card) ≤ 9 * n := by
  have h₁ : ∀ᶠ n : ℕ in atTop,
      (((initialSegment A n).card : ℝ) * (initialSegment B n).card) / (n : ℝ) < 9 / 8 :=
    h.eventually (gt_mem_nhds (show (1 : ℝ) < 9 / 8 by norm_num))
  apply eventually_atTop.mp
  filter_upwards [h₁, eventually_gt_atTop (0:ℕ)] with n hn hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hp
  have hmul := (div_lt_iff₀ hnR).mp hn
  have hr : 8 * (((initialSegment A n).card : ℝ) * (initialSegment B n).card) ≤ 9 * (n : ℝ) := by
    linarith
  exact_mod_cast hr

private def longGap (A : Set ℕ) (q x y : ℕ) : Prop :=
  x ∈ A ∧ y ∈ A ∧ q ≤ x ∧ 3 * x + q ≤ y ∧ ∀ ⦃a : ℕ⦄, a ∈ A → x < a → y ≤ a

private theorem largeGap_or (A B : Set ℕ) {N M K q : ℕ}
    (hAi : A.Infinite) (hBi : B.Infinite)
    (cover : ∀ m ≥ N, ∃ a ∈ A, ∃ b ∈ B, a + b = m)
    (cofinal : ∀ n, ∃ m ≥ n, (initialSegment A m).card * (initialSegment B m).card ≤ m + K)
    (upper : ∀ m ≥ M, 8 * ((initialSegment A m).card * (initialSegment B m).card) ≤ 9 * m) :
    (∃ x y, longGap A (max q N) x y) ∨ (∃ x y, longGap B (max q N) x y) := by
  let C := K + N
  let q' := max q N
  let p := max (q' + 1) (64 * C)
  obtain ⟨N₁, h₁⟩ := eventually_atTop.mp (prefix_card_ge A hAi p)
  obtain ⟨N₂, h₂⟩ := eventually_atTop.mp (prefix_card_ge B hBi p)
  obtain ⟨n, hn, hnBound⟩ := cofinal (max (max N₁ N₂) (max (32 * N) (2 * M + 1)))
  have hnN : 32 * N ≤ n := by omega
  have hnpos : 0<n := by omega
  have hAcard := h₁ n (by omega)
  have hBcard := h₂ n (by omega)
  have hAs : 64 * C ≤ (initialSegment A n).card := (le_max_right _ _).trans hAcard
  have hBs : 64 * C ≤ (initialSegment B n).card := (le_max_right _ _).trans hBcard
  have hAn : q' + 1 ≤ (initialSegment A n).card := (le_max_left _ _).trans hAcard
  have hBn : q' + 1 ≤ (initialSegment B n).card := (le_max_left _ _).trans hBcard
  have hlow : n + 1 - N ≤ (initialSegment A n).card * (initialSegment B n).card := by
    have := prefix_product_lower A B N n cover
    omega
  have hu' (m : ℕ) (hm : n / 2 ≤ m) :
      4 * ((initialSegment A m).card * (initialSegment B m).card) ≤ 5 * m := by
    have hu := upper m (by omega)
    omega
  have hupper : (initialSegment A n).card * (initialSegment B n).card ≤ 2 * n := by
    have hu := upper n (by omega)
    omega
  have hOF := overflow_card_le A B cover hnBound
  obtain ⟨hCA, hCB⟩ := cutoff_loss_small hupper hAs hBs
  rcases upperHalf_empty A B hnN hnpos hAs hBs hlow hupper (hu' (n / 2) le_rfl) hOF with h | h
  · exact Or.inl (gap_from_empty_half A B hAi hAn h hnN (le_max_right _ _) hlow hCA hu' hOF)
  · have hCover' (m) (hm : N ≤ m) : ∃ b ∈ B, ∃ a ∈ A, b + a = m := by
      obtain ⟨a, ha, b, hb, hs⟩ := cover m hm
      exact ⟨b, hb, a, ha, by simpa only [add_comm] using hs⟩
    have hOF' : (overflow B A n).card ≤ C :=
      overflow_card_le B A hCover' (by simpa only [mul_comm] using hnBound)
    have hl' : n + 1 - N ≤ (initialSegment B n).card * (initialSegment A n).card := by
      simpa only [mul_comm] using hlow
    exact Or.inr (gap_from_empty_half B A hBi hBn h hnN (le_max_right _ _) hl' hCB
      (fun m hm ↦ by
        simpa only [Nat.mul_comm (initialSegment A m).card (initialSegment B m).card]
          using hu' m hm)
      hOF')



namespace GapProof

open Finset Finset.HasAntidiagonal

private def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ antidiagonal n, f p.1 * g p.2

private theorem conv_range (f g : ℕ → ℤ) (n : ℕ) :
    conv f g n = ∑ i ∈ range (n + 1), f i * g (n - i) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n

private theorem conv_zero (f g : ℕ → ℤ) : conv f g 0 = f 0 * g 0 := by
  simp [conv_range]

private theorem conv_succ (f g : ℕ → ℤ) (n : ℕ) :
    conv f g (n + 1) = f 0 * g (n + 1) + conv (fun i => f (i + 1)) g n := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_succ]

private theorem conv_add_left (f g h : ℕ → ℤ) (n : ℕ) :
    conv (fun i => f i + g i) h n = conv f h n + conv g h n := by
  simp only [conv_range, add_mul, Finset.sum_add_distrib]

private theorem conv_scale_left (c : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    conv (fun i => c * f i) g n = c * conv f g n := by
  simp only [conv_range, mul_assoc, Finset.mul_sum]

private theorem conv_sub_right (f g h : ℕ → ℤ) (n : ℕ) :
    conv f (fun i => g i - h i) n = conv f g n - conv f h n := by
  simp only [conv_range, mul_sub, Finset.sum_sub_distrib]

private theorem conv_comm (f g : ℕ → ℤ) : conv f g = conv g f := by
  funext n
  calc
    conv f g n = ∑ p ∈ antidiagonal n, g p.2 * f p.1 :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = conv g f n :=
      Finset.Nat.sum_antidiagonal_swap (f := fun p => g p.1 * f p.2)

private theorem conv_assoc (f g h : ℕ → ℤ) (n : ℕ) :
    conv (conv f g) h n = conv f (conv g h) n := by
  induction n generalizing f with
  | zero => simp only [conv_zero, mul_assoc]
  | succ n ih =>
    have hshift : (fun i => conv f g (i + 1)) =
        fun i => f 0 * g (i + 1) + conv (fun j => f (j + 1)) g i := by
      funext i
      exact conv_succ f g i
    rw [conv_succ (conv f g) h n, conv_zero, hshift, conv_add_left, conv_scale_left,
      ih, conv_succ f (conv g h) n, conv_succ g h n, mul_add, mul_assoc, add_assoc]

private noncomputable def mark (P : Prop) : ℤ := by
  classical
  exact if P then 1 else 0

private theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by
  classical
  by_cases h : P <;> simp [mark, h]

private theorem conv_marks (P Q : ℕ → Prop) (n : ℕ) :
    conv (fun i => mark (P i)) (fun i => mark (Q i)) n =
      ∑ i ∈ range (n + 1), mark (P i ∧ Q (n - i)) := by
  classical
  rw [conv_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hp : P i <;> by_cases hq : Q (n - i) <;> simp [mark, hp, hq]

private theorem sum_marks_unique {s : Finset ℕ} {P : ℕ → Prop} {i : ℕ}
    (hi : i ∈ s) (hp : P i) (hu : ∀ j ∈ s, P j → j = i) :
    (∑ j ∈ s, mark (P j)) = 1 := by
  classical
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [mark, hp]
  · intro j hj hji
    have hnot : ¬ P j := fun hjp => hji (hu j hj hjp)
    simp [mark, hnot]

private theorem sum_marks_empty {s : Finset ℕ} {P : ℕ → Prop}
    (he : ∀ j ∈ s, ¬ P j) : (∑ j ∈ s, mark (P j)) = 0 := by
  classical
  exact Finset.sum_eq_zero (fun i hi => by simp [mark, he i hi])

private theorem sum_cut {f : ℕ → ℤ} {x n : ℕ} (hxn : x ≤ n)
    (hf : ∀ i, x < i → f i = 0) :
    (∑ i ∈ range (n + 1), f i) = ∑ i ∈ range (x + 1), f i := by
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro i _ hi
  apply hf
  simp only [Finset.mem_range] at hi
  omega

/-- Uniqueness past `n₀` and a sufficiently long consecutive gap in `A` force the
corresponding interval in `B` to be empty. -/
private theorem forcedGap (A B : Set ℕ) {n₀ x y : ℕ} (hn0 : 1 ≤ n₀)
    (hx : x ∈ A) (hy : y ∈ A)
    (hgap : ∀ ⦃a : ℕ⦄, a ∈ A → x < a → y ≤ a)
    (hx0 : 2 * n₀ ≤ x) (hyx : 3 * x + n₀ ≤ y)
    (hu : ∀ n ≥ n₀, ∃! a : ℕ, a ∈ A ∧ a ≤ n ∧ n - a ∈ B) :
    ∀ ⦃b : ℕ⦄, b ∈ B → ¬ (y + n₀ - x ≤ b ∧ b ≤ y + x + n₀ - 1) := by
  classical
  let f : ℕ → ℤ := fun a => mark (a ∈ A ∧ a ≤ x)
  let r : ℕ → ℤ := fun i => mark (i ≤ x ∧ x - i ∈ A)
  let g : ℕ → ℤ := fun b => mark (b ∈ B)
  let one : ℕ → ℤ := fun _ => 1
  let D : ℕ → ℤ := fun i => one i - conv r g i
  have hfx : f x = 1 := by simp [f, mark, hx]
  have hfOut : ∀ i, x < i → f i = 0 := by
    intro i hi
    simp [f, mark, Nat.not_le.mpr hi]
  have hrOut : ∀ i, x < i → r i = 0 := by
    intro i hi
    simp [r, mark, Nat.not_le.mpr hi]
  have cross {a a' b b' : ℕ} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
      (ht : n₀ ≤ a + b) (he : a + b = a' + b') : a = a' := by
    obtain ⟨c, _, huniq⟩ := hu (a + b) ht
    have h1 : a + b - a = b := by omega
    have h2 : a + b - a' = b' := by omega
    exact (huniq a ⟨ha, by omega, by rw [h1]; exact hb⟩).trans
      (huniq a' ⟨ha', by omega, by rw [h2]; exact hb'⟩).symm
  -- Below y, all representations have their A - coordinate in the truncation.
  have hshort (n : ℕ) (hn : n₀ ≤ n) (hny : n < y) : conv f g n = 1 := by
    obtain ⟨a, ⟨ha, han, hb⟩, huniq⟩ := hu n hn
    have hax : a ≤ x := Nat.le_of_not_gt (fun hxa => by
      have hay := hgap ha hxa
      omega)
    change conv (fun a => mark (a ∈ A ∧ a ≤ x)) (fun b => mark (b ∈ B)) n = 1
    rw [conv_marks]
    refine sum_marks_unique (i := a) (Finset.mem_range.mpr (by omega)) ⟨⟨ha, hax⟩, hb⟩ ?_
    intro j hj hjp
    exact huniq j ⟨hjp.1.1, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hjp.2⟩
  -- Reversal preserves the total of the truncated indicator.
  have htot (n : ℕ) (hn : x ≤ n) : conv f one n = conv r one n := by
    simp only [conv_range, one, mul_one]
    rw [sum_cut (f := f) hn hfOut, sum_cut (f := r) hn hrOut]
    refine Finset.sum_nbij' (fun i => x - i) (fun i => x - i) ?_ ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_range.mpr (by omega)
    · intro i _
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      omega
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      omega
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      have hix : i ≤ x := by omega
      have hrev : x - (x - i) = i := by omega
      simp [f, r, hix, hrev, and_comm]
  -- Convolve the defect of the reverse with f; only indices in the short window matter.
  have hcancel (n : ℕ) (hn : x + n₀ ≤ n) (hny : n < y) : conv f D n = 0 := by
    have hr (n' : ℕ) (hin : n' ∈ range (n + 1)) :
        r n' * conv f g (n - n') = r n' * one (n - n') := by
      by_cases hix : n' ≤ x
      · have hn' : n₀ ≤ n - n' := by omega
        have hny' : n - n' < y := by omega
        rw [hshort _ hn' hny']
      · simp [hrOut _ (Nat.lt_of_not_ge hix)]
    have hlocal : conv r (conv f g) n = conv r one n := by
      simp only [conv_range r]
      exact Finset.sum_congr rfl hr
    change conv f (fun i => one i - conv r g i) n = 0
    rw [conv_sub_right, ← conv_assoc f r g n, conv_comm f r, conv_assoc r f g n,
      hlocal, htot n (by omega), sub_self]
  -- The reflected convolution has at most one representation in this range:
  -- two representations would give a pair of representations of the crossed sum.
  have hDnonneg (n : ℕ) (hn : x + n₀ ≤ n) : 0 ≤ D n := by
    let P : ℕ → Prop := fun i => (i ≤ x ∧ x - i ∈ A) ∧ n - i ∈ B
    have hun (i j : ℕ) (hi : P i) (hj : P j) : j = i := by
      obtain ⟨⟨hix, hiA⟩, hiB⟩ := hi
      obtain ⟨⟨hjx, hjA⟩, hjB⟩ := hj
      have he : x - i + (n - j) = x - j + (n - i) := by omega
      have hh := cross hiA hjA hjB hiB (by omega) he
      omega
    change 0 ≤ 1 - conv (fun i => mark (i ≤ x ∧ x - i ∈ A)) (fun i => mark (i ∈ B)) n
    rw [conv_marks]
    change 0 ≤ 1 - ∑ i ∈ range (n + 1), mark (P i)
    by_cases hex : ∃ i ∈ range (n + 1), P i
    · obtain ⟨i, hi, hip⟩ := hex
      rw [sum_marks_unique hi hip (fun j _ hj => hun i j hip hj)]
      omega
    · rw [sum_marks_empty (fun i hi hp => hex ⟨i, hi, hp⟩)]
      omega
  -- In the upper band all summands are nonnegative, and the x - summand is D(u).
  have hhigh (u : ℕ) (hu₁ : x + n₀ ≤ u) (hu₂ : u < 2 * x + n₀) : D u = 0 := by
    have hz : (∑ a ∈ range (u + x + 1), f a * D (u + x - a)) = 0 :=
      (conv_range f D (u + x)).symm.trans (hcancel (u + x) (by omega) (by omega))
    have hnon (a : ℕ) (_ : a ∈ range (u + x + 1)) : 0 ≤ f a * D (u + x - a) := by
      by_cases hax : a ≤ x
      · exact mul_nonneg (mark_nonneg _) (hDnonneg _ (by omega))
      · simp [hfOut _ (Nat.lt_of_not_ge hax)]
    have hxmem : x ∈ range (u + x + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum hnon hxmem
    have hsub : u + x - x = u := by omega
    rw [hz, hfx, one_mul, hsub] at hsingle
    exact le_antisymm hsingle (hDnonneg u hu₁)
  -- Descend from the upper band. At d + x, terms with a<x have argument >d,
  -- and terms with a>x are zero by support, leaving only D(d).
  have hdown (k : ℕ) : ∀ d, n₀ ≤ d → d < 2 * x + n₀ → x + n₀ ≤ d + k → D d = 0 := by
    induction k with
    | zero =>
      intro d hd₁ hd₂ hd₃
      exact hhigh d (by omega) hd₂
    | succ k ih =>
      intro d hd₁ hd₂ hd₃
      by_cases hk : x + n₀ ≤ d + k
      · exact ih d hd₁ hd₂ hk
      · have hz : (∑ a ∈ range (d + x + 1), f a * D (d + x - a)) = 0 :=
          (conv_range f D (d + x)).symm.trans (hcancel (d + x) (by omega) (by omega))
        rw [Finset.sum_eq_single_of_mem x (Finset.mem_range.mpr (by omega))] at hz
        · simpa [hfx] using hz
        · intro a _ hax
          by_cases ha : a ≤ x
          · rw [ih (d + x - a) (by omega) (by omega) (by omega), mul_zero]
          · simp [hfOut _ (Nat.lt_of_not_ge ha)]
  -- A B - point in the proposed gap yields a reflected representation; crossing
  -- it with y gives two distinct A - coordinates at a sum where uniqueness holds.
  intro b hb ⟨hb₁, hb₂⟩
  let m := b + x - y
  have hm₁ : n₀ ≤ m := by dsimp [m]; omega
  have hm₂ : m < 2 * x + n₀ := by dsimp [m]; omega
  have hdm := hdown x m hm₁ hm₂ (by omega)
  have hforbid (i : ℕ) (hi : i ∈ range (m + 1)) :
      ¬ ((i ≤ x ∧ x - i ∈ A) ∧ m - i ∈ B) := by
    rintro ⟨⟨hix, hiA⟩, hiB⟩
    have him := Finset.mem_range.mp hi
    have he : x - i + b = y + (m - i) := by dsimp [m] at *; omega
    have hh := cross hiA hy hb hiB (by omega) he
    omega
  have hz : conv r g m = 0 :=
    (conv_marks (fun i => i ≤ x ∧ x - i ∈ A) (fun b => b ∈ B) m).trans (sum_marks_empty hforbid)
  change 1 - conv r g m = 0 at hdm
  omega

end GapProof


private theorem conv_swap_outer (f g h : ℕ → ℤ) (n : ℕ) :
    GapProof.conv f (GapProof.conv g h) n = GapProof.conv g (GapProof.conv f h) n := by
  rw [← GapProof.conv_assoc, ← GapProof.conv_assoc, GapProof.conv_comm f g]

private theorem conv_add_right (f g h : ℕ → ℤ) (n : ℕ) :
    GapProof.conv f (fun i ↦ g i + h i) n = GapProof.conv f g n + GapProof.conv f h n := by
  simp only [GapProof.conv_range, mul_add, Finset.sum_add_distrib]

private theorem conv_neg_right (f g : ℕ → ℤ) (n : ℕ) :
    GapProof.conv f (fun i ↦ -g i) n = -GapProof.conv f g n := by
  simp only [GapProof.conv_range, mul_neg, Finset.sum_neg_distrib]

open Classical in
private def indicator (A : Set ℕ) (a : ℕ) : ℤ := if a ∈ A then 1 else 0

private theorem indicator_bounds (A : Set ℕ) (a : ℕ) :
    0 ≤ indicator A a ∧ indicator A a ≤ 1 := by
  classical
  unfold indicator
  split <;> decide

open Classical in
private theorem conv_indicator_card (A B : Set ℕ) (n : ℕ) :
    GapProof.conv (indicator A) (indicator B) n =
      ((Finset.range (n + 1)).filter (fun a ↦ a ∈ A ∧ n - a ∈ B)).card := by
  classical
  rw [GapProof.conv_range]
  have he : ∀ a : ℕ, indicator A a * indicator B (n - a) =
      if a ∈ A ∧ n - a ∈ B then (1 : ℤ) else 0 := by
    intro a
    by_cases ha : a ∈ A <;> by_cases hb : n - a ∈ B <;> simp [indicator, ha, hb]
  simp only [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

open Classical in
private theorem conv_indicator_const_card (A : Set ℕ) (n : ℕ) :
    GapProof.conv (indicator A) (fun _ ↦ 1) n = ((Finset.range (n + 1)).filter (· ∈ A)).card := by
  classical
  simp only [GapProof.conv_range, mul_one, indicator, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem conv_error_upper (f e : ℕ → ℤ) {n N : ℕ} {C : ℤ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hC : 0 ≤ C)
    (he : ∀ j ≤ n, j < N → e j ≤ C)
    (hz : ∀ j ≤ n, N ≤ j → e j = 0) :
    GapProof.conv f e n ≤ (N : ℤ) * C := by
  classical
  rw [GapProof.conv_comm f e, GapProof.conv_range]
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), if j < N then C else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      split_ifs with hh
      · exact (mul_le_mul_of_nonneg_right (he j h hh) (hf _).1).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf (n - j)).2 hC)
      · rw [hz j h (not_lt.mp hh), zero_mul]
    _ = (((Finset.range (n + 1)).filter (· < N)).card : ℤ) * C := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℤ) * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast (show ((Finset.range (n + 1)).filter (· < N)).card ≤ N from
        (Finset.card_le_card (show (Finset.range (n + 1)).filter (· < N) ⊆ Finset.range N from
          fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)).trans_eq
          (Finset.card_range _))

private theorem low_convolution_comp (f g b : ℕ → ℤ) {n N : ℕ} {C : ℤ}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (hC : 0 ≤ C)
    (hb1 : ∀ a ≤ n, a < N → GapProof.conv f b a - 1 ≤ C)
    (hb2 : ∀ a ≤ n, a < N → 0 ≤ GapProof.conv g b a)
    (h1 : ∀ a ≤ n, N ≤ a → GapProof.conv f b a = 1)
    (h2 : ∀ a ≤ n, N ≤ a → GapProof.conv g b a = 1) :
    GapProof.conv f (fun _ ↦ 1) n ≤ GapProof.conv g (fun _ ↦ 1) n + (N : ℤ) * C + N := by
  let d : ℕ → ℤ := fun j ↦ GapProof.conv f b j - 1
  let e : ℕ → ℤ := fun j ↦ GapProof.conv g b j - 1
  have hd : GapProof.conv g d n ≤ (N : ℤ) * C := conv_error_upper g d hg hC hb1 (by
    intro j hj hn; simp [d, h1 j hj hn])
  have he : GapProof.conv f (fun j ↦ -e j) n ≤ (N : ℤ) * 1 :=
    conv_error_upper f _ hf (by decide) (by
      intro j hj hN; dsimp [e]; have := hb2 j hj hN; omega) (by
      intro j hj hn; simp [e, h2 j hj hn])
  rw [conv_neg_right, mul_one] at he
  have hx : GapProof.conv f (fun _ ↦ 1) n + GapProof.conv f e n =
      GapProof.conv g (fun _ ↦ 1) n + GapProof.conv g d n := by
    rw [← conv_add_right, ← conv_add_right]
    have heq : (fun i => (1 : ℤ) + e i) = GapProof.conv g b := by funext i; dsimp [e]; omega
    have hdq : (fun i => (1 : ℤ) + d i) = GapProof.conv f b := by funext i; dsimp [d]; omega
    rw [heq, hdq]
    exact conv_swap_outer f g b n
  omega

private def cutSet (A : Set ℕ) (x : ℕ) : Set ℕ := {a | a ∈ A ∧ a ≤ x}

private def shiftSet (A : Set ℕ) (y : ℕ) : Set ℕ := {a | y + a ∈ A}

private theorem conv_indicator_eq_one {A B : Set ℕ} {n : ℕ}
    (h : ∃! a : ℕ, a ∈ A ∧ a ≤ n ∧ n - a ∈ B) :
    GapProof.conv (indicator A) (indicator B) n = 1 := by
  classical
  rw [conv_indicator_card]
  suffices hn : ((Finset.range (n + 1)).filter (fun a ↦ a ∈ A ∧ n - a ∈ B)).card = 1 by
    exact_mod_cast hn
  rw [Finset.card_eq_one_iff_existsUnique]
  obtain ⟨a, ha, hunique⟩ := h
  refine ⟨a, ?_, fun z hz ↦ ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha.2.1), ha.1, ha.2.2⟩
  · obtain ⟨hz', hzA, hzB⟩ := Finset.mem_filter.mp hz
    exact hunique z ⟨hzA, Nat.le_of_lt_succ (Finset.mem_range.mp hz'), hzB⟩

private theorem shift_unique (A B : Set ℕ) {N x y n : ℕ} (hn0 : 1 ≤ N)
    (hgap : ∀ ⦃a : ℕ⦄, a ∈ A → x < a → y ≤ a) (_hxy : x < y) (hN : N ≤ n)
    (hnx : n ≤ x)
    (forced : ∀ ⦃b : ℕ⦄, b ∈ B → ¬ (y + N - x ≤ b ∧ b ≤ y + x + N - 1))
    (hu : ∀ m ≥ N, ∃! a : ℕ, a ∈ A ∧ a ≤ m ∧ m - a ∈ B) :
    ∃! a : ℕ, a ∈ shiftSet A y ∧ a ≤ n ∧ n - a ∈ B := by
  obtain ⟨a, ha, huniq⟩ := hu (y + n) (by omega)
  obtain ⟨haA, han, hab⟩ := ha
  have hxa : x < a := by
    by_contra! h
    exact forced hab ⟨by omega, by omega⟩
  have hya := hgap haA hxa
  have hr : y + (a - y) = a := by omega
  have hd : n - (a - y) = y + n - a := by omega
  refine ⟨a - y, ⟨?_, by omega, hd.symm ▸ hab⟩, fun z hz ↦ ?_⟩
  · change y + (a - y) ∈ A
    rwa [hr]
  · have hzA : y + z ∈ A := hz.1
    have hzLe : z ≤ n := hz.2.1
    have hdiff : y + n - (y + z) = n - z := by omega
    have he := huniq (y + z) ⟨hzA, by omega, hdiff.symm ▸ hz.2.2⟩
    omega

private theorem shift_prefix_lower (A B : Set ℕ) {N x y : ℕ} (hn0 : 1 ≤ N)
    (hxy : x < y)
    (hgap : ∀ ⦃a : ℕ⦄, a ∈ A → x < a → y ≤ a)
    (forced : ∀ ⦃b : ℕ⦄, b ∈ B → ¬ (y + N - x ≤ b ∧ b ≤ y + x + N - 1))
    (hu : ∀ m ≥ N, ∃! a : ℕ, a ∈ A ∧ a ≤ m ∧ m - a ∈ B) :
    (initialSegment A x).card ≤ (initialSegment (shiftSet A y) x).card + N * N + N := by
  classical
  let f := indicator (cutSet A x)
  let g := indicator (shiftSet A y)
  let b := indicator B
  have hstepOld : ∀ a ≤ x, N ≤ a → GapProof.conv f b a = 1 := by
    intro a ha hn
    apply conv_indicator_eq_one
    obtain ⟨z, hz, huni⟩ := hu a hn
    exact ⟨z, ⟨⟨hz.1, hz.2.1.trans ha⟩, hz.2⟩, fun w hw ↦ huni w ⟨hw.1.1, hw.2⟩⟩
  have hstepNew : ∀ a ≤ x, N ≤ a → GapProof.conv g b a = 1 := by
    intro a ha hn
    exact conv_indicator_eq_one (shift_unique A B hn0 hgap hxy hn ha forced hu)
  have hsmall : ∀ j ≤ x, j < N → GapProof.conv f b j - 1 ≤ (N : ℤ) := by
    intro j _ hj
    change GapProof.conv (indicator (cutSet A x)) (indicator B) j - 1 ≤ (N : ℤ)
    rw [conv_indicator_card]
    have hcard : ((Finset.range (j + 1)).filter (fun a ↦ a ∈ cutSet A x ∧ j - a ∈ B)).card ≤
        j + 1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
    have hcard' : (((Finset.range (j + 1)).filter (fun a ↦ a ∈ cutSet A x ∧ j - a ∈ B)).card : ℤ) ≤
        (j : ℤ) + 1 := by
      exact_mod_cast hcard
    omega
  have low := low_convolution_comp f g b (indicator_bounds _) (indicator_bounds _)
    (Int.natCast_nonneg N) hsmall (fun j _ _ ↦ by
      change 0 ≤ GapProof.conv (indicator (shiftSet A y)) (indicator B) j
      rw [conv_indicator_card]
      exact Int.natCast_nonneg _) hstepOld hstepNew
  have hCut : initialSegment (cutSet A x) x = initialSegment A x := by
    ext a
    simp only [mem_prefix]
    change (a ∈ A ∧ a ≤ x) ∧ a ≤ x ↔ a ∈ A ∧ a ≤ x
    tauto
  dsimp [f, g] at low
  rw [conv_indicator_const_card, conv_indicator_const_card] at low
  change ((initialSegment (cutSet A x) x).card : ℤ) ≤
    (initialSegment (shiftSet A y) x).card + (N : ℤ) * N + N at low
  rw [hCut] at low
  exact_mod_cast low

private theorem shift_prefix_card_le {A : Set ℕ} {x y : ℕ} (hxy : x < y) :
    (initialSegment (shiftSet A y) x).card ≤
      (initialSegment A (y + x)).card - (initialSegment A x).card := by
  classical
  let i : ℕ ↪ ℕ := ⟨fun a ↦ y + a, fun a b h ↦ by change y + a = y + b at h; omega⟩
  have hs : initialSegment A x ⊆ initialSegment A (y + x) := prefix_mono A (by omega)
  rw [← Finset.card_sdiff_of_subset hs, ← Finset.card_map i]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨hs, jle⟩ := mem_prefix.mp hj
  have A_mem : y + j ∈ A := hs
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_prefix.mpr ⟨A_mem, by change y + j≤y + x; omega⟩, fun hm ↦ ?_⟩
  have hx := (mem_prefix.mp hm).2
  change y + j ≤ x at hx
  omega

private theorem impossible_gap_with_small_product (A B : Set ℕ)
    {N M x y : ℕ} (hn0 : 1 ≤ N) (hx : x ∈ A) (hy : y ∈ A)
    (hg : ∀ ⦃a : ℕ⦄, a ∈ A → x < a → y ≤ a)
    (hx0 : 2 * N ≤ x) (hyx : 3 * x + N ≤ y) (hxy : x < y)
    (hu : ∀ t ≥ N, ∃! a : ℕ, a ∈ A ∧ a ≤ t ∧ t - a ∈ B)
    (hlarge : 4 * (N * N + N) ≤ (initialSegment A x).card) (hyl : 8 * N ≤ y) (hm : M ≤ y + x)
    (upper : ∀ m ≥ M, 8 * ((initialSegment A m).card * (initialSegment B m).card) ≤ 9 * m) :
    False := by
  have forced := GapProof.forcedGap A B hn0 hx hy hg hx0 hyx hu
  have shift := shift_prefix_lower A B hn0 hxy hg forced hu
  have slide := shift_prefix_card_le (A := A) hxy
  let a := (initialSegment A x).card
  let a' := (initialSegment A (y + x)).card
  let b := (initialSegment B (y + x)).card
  have hmono : a ≤ a' := Finset.card_le_card (prefix_mono A (by omega))
  change 4 * (N * N + N) ≤ a at hlarge
  change a ≤ (initialSegment (shiftSet A y) x).card + N * N + N at shift
  change (initialSegment (shiftSet A y) x).card ≤ a' - a at slide
  have hA : 7 * a ≤ 4 * a' := by omega
  have hcut : initialSegment A (y - 1) = initialSegment A x := by
    ext j
    simp only [mem_prefix]
    constructor
    · rintro ⟨hj, hj'⟩
      refine ⟨hj, ?_⟩
      by_contra! h
      have := hg hj h
      omega
    · rintro ⟨hj, hj'⟩
      exact ⟨hj, by omega⟩
  have hc (t) (ht : N ≤ t) : ∃ p ∈ A, ∃ q ∈ B, p + q = t := by
    obtain ⟨z, hz, _⟩ := hu t ht
    exact ⟨z, hz.1, t - z, hz.2.2, by have := hz.2.1; omega⟩
  have h := prefix_product_lower A B N (y - 1) hc
  have hlower : y - N ≤ a * (initialSegment B (y - 1)).card := by
    rw [hcut] at h
    change y - 1 + 1 - N + _ + _ ≤ a * (initialSegment B (y - 1)).card at h
    omega
  have hB : y - N ≤ a * b := hlower.trans (Nat.mul_le_mul_left a (Finset.card_le_card
      (prefix_mono B (by omega))))
  have hB' : 7 * y ≤ 8 * (a * b) := by omega
  have hAB : 7 * (a * b) ≤ 4 * (a' * b) := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right b hA
  have hAB' : 56 * (a * b) ≤ 32 * (a' * b) := calc
    _ = 8 * (7 * (a * b)) := by ring
    _ ≤ 8 * (4 * (a' * b)) := Nat.mul_le_mul_left 8 hAB
    _ = _ := by ring
  have hUp := upper (y + x) hm
  change 8 * (a' * b) ≤ 9 * (y + x) at hUp
  omega

private theorem exact_completion_bound (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite)
    (covered : ∀ᶠ t : ℕ in atTop, ∃ a ∈ A, ∃ b ∈ B, a + b = t)
    (hprod : Tendsto
      (fun n : ℕ ↦ (((initialSegment A n).card : ℝ) * (initialSegment B n).card) / (n : ℝ))
      atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ ((initialSegment A n).card : ℝ) * (initialSegment B n).card - (n : ℝ))
      atTop atTop := by
  by_contra h
  obtain ⟨K, cofinal⟩ := cofinal_product_bound A B h
  obtain ⟨N, cov⟩ := eventually_atTop.mp covered
  obtain ⟨M, upper⟩ := eventually_ratio_bound A B hprod
  have cov' (n) (hn : N ≤ n) : ∃ b ∈ B, ∃ a ∈ A, b + a = n := by
    obtain ⟨a, ha, b, hb, he⟩ := cov n hn
    exact ⟨b, hb, a, ha, by simpa only [add_comm] using he⟩
  have cofinal' (n : ℕ) :
      ∃ m ≥ n, (initialSegment B m).card * (initialSegment A m).card ≤ m + K := by
    obtain ⟨m, hm, hp⟩ := cofinal n
    exact ⟨m, hm, by simpa only [mul_comm] using hp⟩
  obtain ⟨N₁, hn₁, u₁⟩ := eventually_unique_of_cofinal_excess_bound A B cov cofinal
  obtain ⟨N₂, _, u₂⟩ := eventually_unique_of_cofinal_excess_bound B A cov' cofinal'
  let Q := max N₁ N₂
  have hQ : 1 ≤ Q := hn₁.trans (le_max_left _ _)
  have hu₁ (n) (hn : Q ≤ n) := u₁ n ((le_max_left _ _).trans hn)
  have hu₂ (n) (hn : Q ≤ n) := u₂ n ((le_max_right _ _).trans hn)
  obtain ⟨T₁, t₁⟩ := eventually_atTop.mp (prefix_card_ge A hA (4 * (Q * Q + Q)))
  obtain ⟨T₂, t₂⟩ := eventually_atTop.mp (prefix_card_ge B hB (4 * (Q * Q + Q)))
  let q := max (max T₁ T₂) (max M (8 * Q))
  have qM : M ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have qQ : 8 * Q ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have q₁ : T₁ ≤ q := (le_max_left _ _).trans (le_max_left _ _)
  have q₂ : T₂ ≤ q := (le_max_right _ _).trans (le_max_left _ _)
  rcases largeGap_or A B (q := q) hA hB cov cofinal upper with
      ⟨x, y, hx, hy, hxq, hyq, hg⟩ | ⟨x, y, hx, hy, hxq, hyq, hg⟩
  · exact impossible_gap_with_small_product A B (N := Q) (M := M) hQ hx hy hg (by omega)
      (by omega) (by omega) hu₁ (t₁ x (by omega)) (by omega) (by omega) upper
  · exact impossible_gap_with_small_product B A (N := Q) (M := M) hQ hx hy hg (by omega)
      (by omega) (by omega) hu₂ (t₂ x (by omega)) (by omega) (by omega)
      (fun m hm ↦ by
        simpa only [Nat.mul_comm (initialSegment A m).card (initialSegment B m).card]
          using upper m hm)

end

@[expose] public section

open Classical in
/-- The counting function `A(x) = |A ∩ [1, x]|`. -/
noncomputable def countingFunction (A : Set ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (· ∈ A)).card

/-- Erdős Problem 785 (Erdős and Danzer): if `A, B` are infinite sets of positive integers, `A + B`
contains all large integers and `A(x) B(x) ∼ x`, then `A(x) B(x) - x → ∞`. -/
def exactComplementsExcessDiverges : Prop :=
  ∀ A B : Set ℕ, A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B →
    (∀ᶠ m : ℕ in Filter.atTop, ∃ a ∈ A, ∃ b ∈ B, a + b = m) →
    Filter.Tendsto (fun x : ℕ => (countingFunction A x * countingFunction B x : ℝ) / x)
      Filter.atTop (nhds 1) →
    Filter.Tendsto (fun x : ℕ => (countingFunction A x * countingFunction B x : ℝ) - x)
      Filter.atTop Filter.atTop

/--
Resolved true: Sárközy and Szemerédi proved that additive complements with `lim sup A(x) B(x) / x ≤
1`, in particular exact ones, have `A(x) B(x) - x → ∞` (as quoted by Fang and Chen);
erdosproblems.com/785 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#785, https://www.erdosproblems.com/785 (status PROVED (LEAN)); resolution: A. Sárközy and E.
Szemerédi, On a problem in additive number theory, Acta Math. Hungar. (1994), 237-245; J.-H. Fang
and Y.-G. Chen, On additive complements, Proc. Amer. Math. Soc. 138 (2010), 1923-1927, Fang-Chen
abstract: for additive complements A, B (infinite sequences of non-negative integers whose sumset
contains all large integers), Sárközy and Szemerédi proved that lim sup A(x)B(x)/x ≤ 1 implies
A(x)B(x) - x → +∞; erdosproblems.com/785: the answer is yes, proved by Sárközy and Szemerédi,
https://doi.org/10.1090/S0002-9939-10-10205-6.
-/
public theorem exactComplementsExcessDiverges_holds : exactComplementsExcessDiverges := by
  intro A B hA hB hA0 hB0 hcover hprod
  have ha (n : ℕ) : countingFunction A n = (initialSegment A n).card := by
    rw [countingFunction, prefix_eq_filter_Icc hA0]
  have hb (n : ℕ) : countingFunction B n = (initialSegment B n).card := by
    rw [countingFunction, prefix_eq_filter_Icc hB0]
  have hp := exact_completion_bound A B hA hB hcover
    (by simpa only [← ha, ← hb] using hprod)
  simpa only [← ha, ← hb] using hp

end

end MathlibExt.NumberTheory.ExactAdditiveComplementsErdosProblem785Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Complete EFX allocations for three additive agents

For three agents with additive valuations of a finite set of goods there is a complete EFX
allocation: no agent values another agent's bundle without any one of its goods more than its own.

## Main results

* `exists_isComplete_partialEFXPredicate`: the theorem.
* `exists_isEFX_fin_three`: the same for real values, as `Indivisible.IsEFX` states EFX, the
  three-agent counterpart of `Indivisible.exists_isEFX_fin_two`.

## Implementation notes

* Valuations are `PartialEFXAllocation.ValuationProfile`s, with additivity a hypothesis
  (`v i S = ∑ g ∈ S, v i {g}`). The proof works with the real values `u g` of single goods, their
  sums `∑ g ∈ S, u g` over sets of goods, and partitions `X : Fin n → Finset γ` of a set of
  goods into labelled bundles (`IsPartitionOf`, with `tri` and `pair` for three and two bundles). A
  bundle `X k` is EFX-feasible for `u` if `u` values it at least as much as every other bundle
  without any one of its goods (`Feasible`).
* **One valuation** (`exists_feasible_partition`): for an additive valuation with positive
  values, a partition of a set whose bundles are worth at least `c` each can be replaced by one
  whose bundles are all EFX-feasible and still worth at least `c` each. Take a partition
  minimizing the sum of the squared values: moving a good out of a bundle that a less valuable
  bundle strongly envies, into that bundle, would lower the sum.
* **The invariant** (`IsInvariant`): agent `0` finds the bundles `0` and `1` EFX-feasible, and
  agent `1` or agent `2` finds the bundle `2` EFX-feasible. The potential is agent `0`'s smaller
  value of the bundles `0` and `1` (`potential`), and invariant partitions exist
  (`exists_isInvariant_of_le`). A non-degenerate instance, in which every good has positive value
  and distinct sets of goods have distinct values, has an EFX allocation
  (`exists_isEFXAllocation_of_nondegenerate`), by contradiction: if it had none, the source's
  reallocation would turn an invariant partition of maximal potential into one of higher
  potential (`IsInvariant.exists_lt`). Its two cases are `exists_isInvariant_caseA` and
  `exists_isInvariant_caseB`, after `exists_isInvariant_lt_of_le` has ruled out the easy
  assignments, which would give an EFX allocation (`exists_isEFXAllocation_of_assign`). Each ends
  in `exists_isInvariant_ge`: the new partition is invariant, or agent `0` values its bundle `2`
  above one of the others, so that one valuation re-partitions it. `exists_isInvariant_compress`
  does this for a bundle that agent `0` strongly envies, keeping a smallest subset of it that
  agent `0` values above its own bundle (`exists_minimal_subset`).
* **Non-degeneracy** (`exists_perturbation`): add `ε 2 ^ e(g)` to the values of the goods, for an
  enumeration `e` of them (`weight`) and `ε` small against the smallest gap between two distinct
  values of an agent (`exists_gap`). This makes the instance non-degenerate
  (`sumv_weight_injective`) and keeps every strict inequality, so an EFX allocation of the new
  instance is EFX for the original one (`exists_isEFXAllocation`).

Public helper: `exists_isEFX_fin_three`. The other declarations are private.

## References

* B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, Journal of the ACM
  71(1) (2024) (EC 2020); numbering of arXiv:2002.05119v3 (the version read).
* H. Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn and R. Mehta, *EFX: a simpler
  approach and an (almost) optimal guarantee via rainbow cycle number*, EC 2023; Operations
  Research 73(2) (2025), 738–751; numbering of arXiv:2205.07638v2 (the version read, titled
  *EFX allocations: simplifications and improvements*).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.ThreeAgentEFX

open Finset

variable {γ : Type*}

/-! ### Additive values -/

private theorem sumv_empty (u : γ → ℝ) : (∅ : Finset γ).sum u = 0 := sum_empty

private theorem sumv_nonneg {u : γ → ℝ} (hu : ∀ g, 0 ≤ u g) (S : Finset γ) : 0 ≤ S.sum u :=
  sum_nonneg fun g _ => hu g

private theorem sumv_mono {u : γ → ℝ} (hu : ∀ g, 0 ≤ u g) {S T : Finset γ} (h : S ⊆ T) :
    S.sum u ≤ T.sum u :=
  sum_le_sum_of_subset_of_nonneg h fun g _ _ => hu g

private theorem sumv_pos {u : γ → ℝ} (hu : ∀ g, 0 < u g) {S : Finset γ} (h : S.Nonempty) :
    0 < S.sum u :=
  sum_pos (fun g _ => hu g) h

private theorem eq_empty_of_val_nonpos {u : γ → ℝ} (hu : ∀ g, 0 < u g) {S : Finset γ}
    (h : S.sum u ≤ 0) : S = ∅ :=
  not_nonempty_iff_eq_empty.1 fun hS => (sumv_pos hu hS).not_ge h

variable [DecidableEq γ]

private theorem sumv_insert (u : γ → ℝ) {g : γ} {S : Finset γ} (hg : g ∉ S) :
    (insert g S).sum u = S.sum u + u g := by
  rw [sum_insert hg, add_comm]

private theorem sumv_erase (u : γ → ℝ) {g : γ} {S : Finset γ} (hg : g ∈ S) :
    (S.erase g).sum u = S.sum u - u g :=
  sum_erase_eq_sub hg

private theorem sumv_union (u : γ → ℝ) {S T : Finset γ} (h : Disjoint S T) :
    (S ∪ T).sum u = S.sum u + T.sum u :=
  sum_union h

private theorem sumv_erase_le {u : γ → ℝ} (hu : ∀ g, 0 ≤ u g) (S : Finset γ) (g : γ) :
    (S.erase g).sum u ≤ S.sum u :=
  sumv_mono hu (erase_subset g S)

-- A subset `Z` of `B` that `u` values above `t`, no proper subset of which `u` values above `t`.
private theorem exists_minimal_subset {u : γ → ℝ} {B : Finset γ} {t : ℝ} (hB : t < B.sum u) :
    ∃ Z ⊆ B, t < Z.sum u ∧ ∀ h ∈ Z, (Z.erase h).sum u ≤ t := by
  classical
  set C := B.powerset.filter fun Z => t < Z.sum u
  obtain ⟨Z, hZC, hmin⟩ :=
    exists_min_image C Finset.card ⟨B, mem_filter.2 ⟨mem_powerset_self B, hB⟩⟩
  obtain ⟨hZB, hZ⟩ := mem_filter.1 hZC
  refine ⟨Z, mem_powerset.1 hZB, hZ, fun h hh => not_lt.1 fun hlt => ?_⟩
  have := hmin (Z.erase h) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset h Z).trans
    (mem_powerset.1 hZB)), hlt⟩)
  have := card_erase_lt_of_mem hh
  omega

/-! ### Partitions -/

section Partitions

variable {n : ℕ}

-- The bundles `X b` split the set `S`: they are pairwise disjoint and cover `S`.
private def IsPartitionOf (X : Fin n → Finset γ) (S : Finset γ) : Prop :=
  (∀ a b, a ≠ b → Disjoint (X a) (X b)) ∧ univ.biUnion X = S

-- For the additive valuation `u`, the bundle `X k` is EFX-feasible: `u` values it at least as
-- much as every other bundle without any one of its goods.
private def Feasible (u : γ → ℝ) (X : Fin n → Finset γ) (k : Fin n) : Prop :=
  ∀ l, l ≠ k → ∀ h ∈ X l, ((X l).erase h).sum u ≤ (X k).sum u

private theorem IsPartitionOf.eq_of_mem {X : Fin n → Finset γ} {S : Finset γ}
    (hX : IsPartitionOf X S) {x : γ} {a b : Fin n} (ha : x ∈ X a) (hb : x ∈ X b) : a = b := by
  by_contra hab
  exact disjoint_left.1 (hX.1 a b hab) ha hb

private theorem IsPartitionOf.mem_iff {X : Fin n → Finset γ} {S : Finset γ} (hX : IsPartitionOf X S)
    {x : γ} : x ∈ S ↔ ∃ b, x ∈ X b := by
  rw [← hX.2]
  simp

private theorem IsPartitionOf.subset {X : Fin n → Finset γ} {S : Finset γ} (hX : IsPartitionOf X S)
    (b : Fin n) : X b ⊆ S := fun _ hx => hX.mem_iff.2 ⟨b, hx⟩

-- A bundle that `u` values at least as much as every bundle is EFX-feasible.
private theorem feasible_of_le {u : γ → ℝ} (hu : ∀ g, 0 ≤ u g) {X : Fin n → Finset γ} {k : Fin n}
    (h : ∀ l, (X l).sum u ≤ (X k).sum u) : Feasible u X k :=
  fun l _ g _ => (sumv_erase_le hu _ g).trans (h l)

-- Reindexing the bundles of a partition by an injective map gives a partition.
private theorem IsPartitionOf.comp {X : Fin n → Finset γ} {S : Finset γ} (hX : IsPartitionOf X S)
    {τ : Fin n → Fin n} (hτ : Function.Injective τ) : IsPartitionOf (X ∘ τ) S := by
  refine ⟨fun a b hab => hX.1 _ _ (hτ.ne hab), ?_⟩
  ext x
  rw [← hX.2]
  simp only [mem_biUnion, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨τ b, hb⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (Finite.injective_iff_surjective.1 hτ) b
    exact ⟨a, hb⟩

private theorem feasible_comp_iff {u : γ → ℝ} {X : Fin n → Finset γ} {τ : Fin n → Fin n}
    (hτ : Function.Injective τ) {k : Fin n} : Feasible u (X ∘ τ) k ↔ Feasible u X (τ k) := by
  constructor
  · intro h l hl g hg
    obtain ⟨a, rfl⟩ := (Finite.injective_iff_surjective.1 hτ) l
    exact h a (fun e => hl (e ▸ rfl)) g hg
  · intro h l hl g hg
    exact h (τ l) (hτ.ne hl) g hg

end Partitions

/-! ### Three bundles -/

-- The three bundles `A`, `B` and `C`.
private def tri (A B C : Finset γ) : Fin 3 → Finset γ :=
  ![A, B, C]

omit [DecidableEq γ] in
@[simp] private theorem tri_zero (A B C : Finset γ) : tri A B C 0 = A := rfl
omit [DecidableEq γ] in
@[simp] private theorem tri_one (A B C : Finset γ) : tri A B C 1 = B := rfl
omit [DecidableEq γ] in
@[simp] private theorem tri_two (A B C : Finset γ) : tri A B C 2 = C := rfl

-- Three pairwise disjoint bundles with union `S` partition `S`.
private theorem isPartitionOf_tri {A B C S : Finset γ} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hU : A ∪ B ∪ C = S) : IsPartitionOf (tri A B C) S := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [disjoint_comm]
  · rw [← hU]
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨b, hb⟩
      fin_cases b <;> simp_all
    · rintro ((h | h) | h)
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

-- The first of three bundles is EFX-feasible if the others, without any one of their goods, are
-- worth at most as much.
private theorem feasible_tri_zero {u : γ → ℝ} {A B C : Finset γ}
    (hB : ∀ h ∈ B, (B.erase h).sum u ≤ A.sum u)
    (hC : ∀ h ∈ C, (C.erase h).sum u ≤ A.sum u) :
    Feasible u (tri A B C) 0 := by
  intro l hl g hg
  fin_cases l
  · exact absurd rfl hl
  · exact hB g hg
  · exact hC g hg

-- The same for the second of three bundles.
private theorem feasible_tri_one {u : γ → ℝ} {A B C : Finset γ}
    (hA : ∀ h ∈ A, (A.erase h).sum u ≤ B.sum u)
    (hC : ∀ h ∈ C, (C.erase h).sum u ≤ B.sum u) :
    Feasible u (tri A B C) 1 := by
  intro l hl g hg
  fin_cases l
  · exact hA g hg
  · exact absurd rfl hl
  · exact hC g hg

-- The same for the third of three bundles.
private theorem feasible_tri_two {u : γ → ℝ} {A B C : Finset γ}
    (hA : ∀ h ∈ A, (A.erase h).sum u ≤ C.sum u)
    (hB : ∀ h ∈ B, (B.erase h).sum u ≤ C.sum u) :
    Feasible u (tri A B C) 2 := by
  intro l hl g hg
  fin_cases l
  · exact hA g hg
  · exact hB g hg
  · exact absurd rfl hl

/-! ### Identical valuations -/

section Identical

variable {n : ℕ}

-- Move the good `h` into the bundle `k`.
private def move (X : Fin n → Finset γ) (h : γ) (k : Fin n) : Fin n → Finset γ :=
  fun b => if b = k then insert h (X b) else (X b).erase h

private theorem move_self (X : Fin n → Finset γ) (h : γ) (k : Fin n) :
    move X h k k = insert h (X k) := by
  simp [move]

private theorem move_of_ne (X : Fin n → Finset γ) (h : γ) {k b : Fin n} (hb : b ≠ k) :
    move X h k b = (X b).erase h := by
  simp [move, hb]

private theorem mem_move {X : Fin n → Finset γ} {h x : γ} {k b : Fin n} :
    x ∈ move X h k b ↔ (b = k ∧ (x = h ∨ x ∈ X b)) ∨ (b ≠ k ∧ x ≠ h ∧ x ∈ X b) := by
  unfold move
  split_ifs with hb <;> simp [hb]

private theorem isPartitionOf_move {X : Fin n → Finset γ} {S : Finset γ}
    (hX : IsPartitionOf X S) {h : γ} (hh : h ∈ S) (k : Fin n) : IsPartitionOf (move X h k) S := by
  refine ⟨fun a b hab => disjoint_left.2 fun x hxa hxb => ?_, ?_⟩
  · rw [mem_move] at hxa hxb
    rcases hxa with ⟨rfl, hxa⟩ | ⟨ha, hxh, hxa⟩ <;> rcases hxb with ⟨rfl, hxb⟩ | ⟨hb, hxh', hxb⟩
    · exact hab rfl
    · rcases hxa with rfl | hxa
      · exact hxh' rfl
      · exact hab (hX.eq_of_mem hxa hxb)
    · rcases hxb with rfl | hxb
      · exact hxh rfl
      · exact hab (hX.eq_of_mem hxa hxb)
    · exact hab (hX.eq_of_mem hxa hxb)
  · ext x
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨b, hb⟩
      rw [mem_move] at hb
      rcases hb with ⟨rfl, rfl | hb⟩ | ⟨-, -, hb⟩
      · exact hh
      · exact hX.subset _ hb
      · exact hX.subset _ hb
    · intro hx
      by_cases hxh : x = h
      · exact ⟨k, mem_move.2 (Or.inl ⟨rfl, Or.inl hxh⟩)⟩
      · obtain ⟨b, hb⟩ := hX.mem_iff.1 hx
        by_cases hbk : b = k
        · exact ⟨b, mem_move.2 (Or.inl ⟨hbk, Or.inr hb⟩)⟩
        · exact ⟨b, mem_move.2 (Or.inr ⟨hbk, hxh, hb⟩)⟩

-- For an additive valuation `u` with positive values, every partition of `S` into `n` bundles that
-- `u` values at least `c` each can be replaced by one whose bundles are all EFX-feasible for `u`,
-- still valued at least `c` each: one minimizing the sum of the squared values.
private theorem exists_feasible_partition [Finite γ] {u : γ → ℝ} (hu : ∀ g, 0 < u g) {S : Finset γ}
    {X : Fin n → Finset γ} (hX : IsPartitionOf X S) {c : ℝ} (hc : ∀ b, c ≤ (X b).sum u) :
    ∃ Y : Fin n → Finset γ, IsPartitionOf Y S ∧ (∀ k, Feasible u Y k) ∧ ∀ b, c ≤ (Y b).sum u := by
  classical
  have := Fintype.ofFinite γ
  set C := (univ : Finset (Fin n → Finset γ)).filter
    (fun Y => IsPartitionOf Y S ∧ ∀ b, c ≤ (Y b).sum u)
  obtain ⟨Y, hYC, hmin⟩ := exists_min_image C (fun Y => ∑ b, (Y b).sum u ^ 2)
    ⟨X, mem_filter.2 ⟨mem_univ _, hX, hc⟩⟩
  obtain ⟨-, hY, hYc⟩ := mem_filter.1 hYC
  refine ⟨Y, hY, fun k l hl h hh => not_lt.1 fun hlt => ?_, hYc⟩
  -- moving `h` into the bundle `k` keeps the lower bound and lowers the sum of the squares
  have hhS : h ∈ S := hY.subset l hh
  have hhk : h ∉ Y k := fun hk => hl (hY.eq_of_mem hh hk)
  have hkl : k ≠ l := fun e => hl e.symm
  have hY' : IsPartitionOf (move Y h k) S := isPartitionOf_move hY hhS k
  have hx : 0 < u h := hu h
  have hlt' : (Y k).sum u + u h < (Y l).sum u := by
    rw [sumv_erase u hh] at hlt
    linarith
  have hval : ∀ b, (move Y h k b).sum u =
      (Y b).sum u + (if b = k then u h else 0) - (if b = l then u h else 0) := by
    intro b
    by_cases hbk : b = k
    · rw [hbk, move_self, sumv_insert u hhk]
      simp [hkl]
    · by_cases hbl : b = l
      · rw [hbl, move_of_ne Y h hl, sumv_erase u hh]
        simp [hl]
      · have : h ∉ Y b := fun hb => hbl (hY.eq_of_mem hb hh)
        rw [move_of_ne Y h hbk, erase_eq_of_notMem this]
        simp [hbk, hbl]
  have hc' : ∀ b, c ≤ (move Y h k b).sum u := by
    intro b
    rw [hval b]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hkl
    · linarith [hYc b]
    · subst h2
      linarith [hYc k]
    · linarith [hYc b]
  have hsq : ∀ b, (move Y h k b).sum u ^ 2 = (Y b).sum u ^ 2 +
      (if b = k then 2 * (Y k).sum u * u h + u h ^ 2 else 0) +
      (if b = l then -2 * (Y l).sum u * u h + u h ^ 2 else 0) := by
    intro b
    rw [hval b]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hkl
    · subst h1
      ring
    · subst h2
      ring
    · ring
  have hsum : ∑ b, (move Y h k b).sum u ^ 2 = ∑ b, (Y b).sum u ^ 2 +
      (2 * (Y k).sum u * u h + u h ^ 2) + (-2 * (Y l).sum u * u h + u h ^ 2) := by
    simp only [hsq, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have := hmin (move Y h k) (mem_filter.2 ⟨mem_univ _, hY', hc'⟩)
  rw [hsum] at this
  nlinarith

end Identical

private theorem IsPartitionOf.tri_parts {A B C S : Finset γ} (h : IsPartitionOf (tri A B C) S) :
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = S := by
  refine ⟨h.1 0 1 (by decide), h.1 0 2 (by decide), h.1 1 2 (by decide), ?_⟩
  ext x
  rw [h.mem_iff]
  simp only [mem_union]
  constructor
  · rintro ((hx | hx) | hx)
    exacts [⟨0, hx⟩, ⟨1, hx⟩, ⟨2, hx⟩]
  · rintro ⟨b, hb⟩
    fin_cases b <;> simp_all

-- Two bundles `A` and `B`.
private def pair (A B : Finset γ) : Fin 2 → Finset γ :=
  ![A, B]

omit [DecidableEq γ] in
@[simp] private theorem pair_zero (A B : Finset γ) : pair A B 0 = A := rfl
omit [DecidableEq γ] in
@[simp] private theorem pair_one (A B : Finset γ) : pair A B 1 = B := rfl

-- Two disjoint bundles with union `S` partition `S`.
private theorem isPartitionOf_pair {A B S : Finset γ} (hAB : Disjoint A B) (hU : A ∪ B = S) :
    IsPartitionOf (pair A B) S := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [disjoint_comm]
  · rw [← hU]
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨b, hb⟩
      fin_cases b <;> simp_all
    · rintro (h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩]

private theorem fin3_cases {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 3) :
    x = a ∨ x = b ∨ x = c := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases c with ⟨c, hc⟩
  rcases x with ⟨x, hx⟩
  simp only [ne_eq, Fin.mk.injEq] at hab hac hbc ⊢
  omega

private theorem fin2_cases {a b : Fin 2} (hab : a ≠ b) (x : Fin 2) : x = a ∨ x = b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases x with ⟨x, hx⟩
  simp only [ne_eq, Fin.mk.injEq] at hab ⊢
  omega

/-! ### Three agents -/

section ThreeAgents

variable [Fintype γ] (v : Fin 3 → γ → ℝ)

-- The partitions of the goods that the source's procedure keeps: agent `0` finds the bundles `0`
-- and `1` EFX-feasible, and agent `1` or agent `2` finds the bundle `2` EFX-feasible.
private def IsInvariant (X : Fin 3 → Finset γ) : Prop :=
  IsPartitionOf X univ ∧ Feasible (v 0) X 0 ∧ Feasible (v 0) X 1 ∧
    (Feasible (v 1) X 2 ∨ Feasible (v 2) X 2)

-- The potential `min (v 0 (X 0)) (v 0 (X 1))`.
private def potential (X : Fin 3 → Finset γ) : ℝ :=
  min ((X 0).sum (v 0)) ((X 1).sum (v 0))

-- An EFX allocation: agent `i` receives the bundle `A i`, and finds it EFX-feasible.
private def IsEFXAllocation (A : Fin 3 → Finset γ) : Prop :=
  IsPartitionOf A univ ∧ ∀ i, Feasible (v i) A i

-- If the agents `0`, `j` and `k` find the distinct bundles `b₀`, `b₁` and `b₂` EFX-feasible,
-- giving them these bundles is an EFX allocation.
private theorem exists_isEFXAllocation_of_assign {X : Fin 3 → Finset γ} (hX : IsPartitionOf X univ)
    {j k b₀ b₁ b₂ : Fin 3} (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) (h01 : b₀ ≠ b₁)
    (h02 : b₀ ≠ b₂) (h12 : b₁ ≠ b₂) (f₀ : Feasible (v 0) X b₀) (f₁ : Feasible (v j) X b₁)
    (f₂ : Feasible (v k) X b₂) : ∃ A, IsEFXAllocation v A := by
  set τ : Fin 3 → Fin 3 := fun a => if a = 0 then b₀ else if a = j then b₁ else b₂ with hτ
  have hτ0 : τ 0 = b₀ := by simp [τ]
  have hτj : τ j = b₁ := by simp [τ, hj]
  have hτk : τ k = b₂ := by simp [τ, hk, hjk.symm]
  have hcases : ∀ a, a = 0 ∨ a = j ∨ a = k := fin3_cases hj.symm hk.symm hjk
  have hinj : Function.Injective τ := by
    refine Finite.injective_iff_surjective.2 fun b => ?_
    rcases fin3_cases h01 h02 h12 b with rfl | rfl | rfl
    exacts [⟨0, hτ0⟩, ⟨j, hτj⟩, ⟨k, hτk⟩]
  refine ⟨X ∘ τ, hX.comp hinj, fun a => ?_⟩
  rw [feasible_comp_iff hinj]
  rcases hcases a with ha | ha | ha <;> rw [ha]
  · rwa [hτ0]
  · rwa [hτj]
  · rwa [hτk]

variable {v}

-- A partition whose bundles agent `0` values at least `c` each gives an invariant partition of
-- potential at least `c`: the bundles of an EFX partition for agent `0`'s valuation, with agent `1`
-- taking the one it values most as the bundle `2`.
private theorem exists_isInvariant_of_le (hpos : ∀ i g, 0 < v i g) {Z : Fin 3 → Finset γ}
    (hZ : IsPartitionOf Z univ) {c : ℝ} (hc : ∀ b, c ≤ (Z b).sum (v 0)) :
    ∃ Y, IsInvariant v Y ∧ c ≤ potential v Y := by
  obtain ⟨Y, hY, hfeas, hYc⟩ := exists_feasible_partition (hpos 0) hZ hc
  obtain ⟨b, -, hb⟩ := exists_max_image univ (fun b => (Y b).sum (v 1)) univ_nonempty
  set σ := Equiv.swap b 2
  refine ⟨Y ∘ σ, ⟨hY.comp σ.injective, ?_, ?_, Or.inl ?_⟩, le_min (hYc _) (hYc _)⟩
  · rw [feasible_comp_iff σ.injective]
    exact hfeas _
  · rw [feasible_comp_iff σ.injective]
    exact hfeas _
  · rw [feasible_comp_iff σ.injective, show σ 2 = b from Equiv.swap_apply_right b 2]
    exact feasible_of_le (fun g => (hpos 1 g).le) fun l => hb l (mem_univ l)

-- A partition whose bundle `2` agent `1` or `2` finds EFX-feasible, and whose bundles `0` and `1`
-- agent `0` finds EFX-feasible against each other, either is invariant or, as agent `0` then
-- values the bundle `2` above one of the others, gives an invariant partition of potential at
-- least its own.
private theorem exists_isInvariant_ge (hpos : ∀ i g, 0 < v i g) {Z : Fin 3 → Finset γ}
    (hZ : IsPartitionOf Z univ) (h2 : Feasible (v 1) Z 2 ∨ Feasible (v 2) Z 2)
    (h01 : ∀ h ∈ Z 1, ((Z 1).erase h).sum (v 0) ≤ (Z 0).sum (v 0))
    (h10 : ∀ h ∈ Z 0, ((Z 0).erase h).sum (v 0) ≤ (Z 1).sum (v 0)) :
    ∃ Y, IsInvariant v Y ∧ potential v Z ≤ potential v Y := by
  by_cases hf : Feasible (v 0) Z 0 ∧ Feasible (v 0) Z 1
  · exact ⟨Z, ⟨hZ, hf.1, hf.2, h2⟩, le_rfl⟩
  · refine exists_isInvariant_of_le hpos hZ fun b => ?_
    have hnn : ∀ g, 0 ≤ v 0 g := fun g => (hpos 0 g).le
    have h2' : potential v Z ≤ (Z 2).sum (v 0) := by
      rw [not_and_or] at hf
      rcases hf with hf | hf <;> simp only [Feasible, not_forall, not_le] at hf <;>
        obtain ⟨l, hl, h, hh, hlt⟩ := hf <;> fin_cases l
      · exact absurd rfl hl
      · exact absurd (h01 h hh) (not_le.2 hlt)
      · exact (min_le_left _ _).trans (hlt.le.trans (sumv_erase_le hnn _ _))
      · exact absurd (h10 h hh) (not_le.2 hlt)
      · exact absurd rfl hl
      · exact (min_le_right _ _).trans (hlt.le.trans (sumv_erase_le hnn _ _))
    fin_cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact h2'

-- Compressing a bundle: if agent `0` strongly envies the bundle `B` of the partition
-- `(A₀, B, B')`, a smallest subset of `B` that it values above `A₀` gives, with the rest of `B`
-- added to `B'`, a partition that is invariant or leads to one, of potential at least `v 0 A₀`, as
-- long as agent `a` finds the enlarged bundle EFX-feasible.
private theorem exists_isInvariant_compress (hpos : ∀ i g, 0 < v i g) {A₀ B B' : Finset γ}
    (hpart : IsPartitionOf (tri A₀ B B') univ) {a : Fin 3} (ha : a = 1 ∨ a = 2) {h : γ}
    (hlt : A₀.sum (v 0) < (B.erase h).sum (v 0))
    (hcert : ∀ B₀ ⊆ B, Feasible (v a) (tri A₀ B₀ (B' ∪ (B \ B₀))) 2) :
    ∃ Y, IsInvariant v Y ∧ A₀.sum (v 0) ≤ potential v Y := by
  have hnn : ∀ g, 0 ≤ v 0 g := fun g => (hpos 0 g).le
  obtain ⟨hAB, hAB', hBB', hU⟩ := hpart.tri_parts
  obtain ⟨B₀, hB₀B, hB₀gt, hB₀min⟩ :=
    exists_minimal_subset (hlt.trans_le (sumv_erase_le hnn B h))
  have hZ : IsPartitionOf (tri A₀ B₀ (B' ∪ (B \ B₀))) univ := by
    refine isPartitionOf_tri (hAB.mono_right hB₀B) ?_ ?_ ?_
    · exact disjoint_union_right.2 ⟨hAB', hAB.mono_right sdiff_subset⟩
    · exact disjoint_union_right.2 ⟨hBB'.mono_left hB₀B, disjoint_sdiff⟩
    · rw [← hU]
      ext x
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro ((hx | hx) | hx | ⟨hx, -⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr (hB₀B hx))
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
      · rintro ((hx | hx) | hx)
        · exact Or.inl (Or.inl hx)
        · by_cases hx' : x ∈ B₀
          · exact Or.inl (Or.inr hx')
          · exact Or.inr (Or.inr ⟨hx, hx'⟩)
        · exact Or.inr (Or.inl hx)
  obtain ⟨Y, hY, hYge⟩ := exists_isInvariant_ge hpos hZ
    (by rcases ha with rfl | rfl; exacts [Or.inl (hcert B₀ hB₀B), Or.inr (hcert B₀ hB₀B)])
    (fun g hg => hB₀min g hg)
    (fun g hg => (sumv_erase_le hnn A₀ g).trans hB₀gt.le)
  refine ⟨Y, hY, le_trans ?_ hYge⟩
  exact le_min le_rfl hB₀gt.le

-- The first case of the source's reallocation: agent `i`, one of agents `1` and `2`, values the
-- bundle `2` without its good `g` above the bundle `0` with `g` added. Agent `0` then takes a
-- smallest subset of the bundle `0` with `g` added that it values above the bundle `0`, and the
-- rest goes to the bundle `2`.
private theorem exists_isInvariant_caseA (hpos : ∀ i g, 0 < v i g) {X : Fin 3 → Finset γ}
    (hX : IsPartitionOf X univ) (hX0 : Feasible (v 0) X 0)
    (hle : (X 0).sum (v 0) ≤ (X 1).sum (v 0)) (hstrict : (X 0).sum (v 0) < (X 1).sum (v 0))
    {i : Fin 3} (hi : i = 1 ∨ i = 2) {g : γ} (hg : g ∈ X 2)
    (hA : (insert g (X 0)).sum (v i) < ((X 2).erase g).sum (v i))
    (h1 : (X 1).sum (v i) < ((X 2).erase g).sum (v i)) :
    ∃ Y, IsInvariant v Y ∧ potential v X < potential v Y := by
  have hnn : ∀ i g, 0 ≤ v i g := fun i g => (hpos i g).le
  have hd : ∀ {x : γ} {a b : Fin 3}, x ∈ X a → x ∈ X b → a = b := fun ha hb => hX.eq_of_mem ha hb
  have hg0 : g ∉ X 0 := fun h => absurd (hd h hg) (by decide)
  have hgval : (X 0).sum (v 0) < (insert g (X 0)).sum (v 0) := by
    rw [sumv_insert _ hg0]
    linarith [hpos 0 g]
  obtain ⟨X₁, hX₁sub, hX₁gt, hX₁min⟩ := exists_minimal_subset hgval
  set R := (X 2).erase g ∪ (insert g (X 0) \ X₁)
  have hZ : IsPartitionOf (tri X₁ (X 1) R) univ := by
    refine isPartitionOf_tri (disjoint_left.2 fun x hx hx1 => ?_)
      (disjoint_left.2 fun x hx hxR => ?_) (disjoint_left.2 fun x hx1 hxR => ?_) ?_
    · rcases mem_insert.1 (hX₁sub hx) with rfl | hx0
      · exact absurd (hd hx1 hg) (by decide)
      · exact absurd (hd hx0 hx1) (by decide)
    · rcases mem_union.1 hxR with hxR | hxR
      · obtain ⟨hxg, hx2⟩ := mem_erase.1 hxR
        rcases mem_insert.1 (hX₁sub hx) with rfl | hx0
        · exact hxg rfl
        · exact absurd (hd hx0 hx2) (by decide)
      · exact (mem_sdiff.1 hxR).2 hx
    · rcases mem_union.1 hxR with hxR | hxR
      · exact absurd (hd hx1 (mem_erase.1 hxR).2) (by decide)
      · rcases mem_insert.1 (mem_sdiff.1 hxR).1 with rfl | hx0
        · exact absurd (hd hx1 hg) (by decide)
        · exact absurd (hd hx0 hx1) (by decide)
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨b, hb⟩ := hX.mem_iff.1 (mem_univ x)
      simp only [mem_union, mem_sdiff, mem_erase, mem_insert, R]
      fin_cases b
      · by_cases hx : x ∈ X₁
        · exact Or.inl (Or.inl hx)
        · exact Or.inr (Or.inr ⟨Or.inr hb, hx⟩)
      · exact Or.inl (Or.inr hb)
      · by_cases hxg : x = g
        · by_cases hx : x ∈ X₁
          · exact Or.inl (Or.inl hx)
          · exact Or.inr (Or.inr ⟨Or.inl hxg, hx⟩)
        · exact Or.inr (Or.inl ⟨hxg, hb⟩)
  have hR : ((X 2).erase g).sum (v i) ≤ R.sum (v i) := sumv_mono (hnn i) subset_union_left
  have hfeas : Feasible (v i) (tri X₁ (X 1) R) 2 := by
    refine feasible_tri_two (fun h hh => ?_) (fun h hh => ?_)
    · calc (X₁.erase h).sum (v i) ≤ (insert g (X 0)).sum (v i) :=
            sumv_mono (hnn i) ((erase_subset h X₁).trans hX₁sub)
        _ ≤ R.sum (v i) := hA.le.trans hR
    · exact (sumv_erase_le (hnn i) _ h).trans (h1.le.trans hR)
  obtain ⟨Y, hY, hYge⟩ := exists_isInvariant_ge hpos hZ
    (by rcases hi with rfl | rfl; exacts [Or.inl hfeas, Or.inr hfeas])
    (fun h hh => (hX0 1 (by decide) h hh).trans hX₁gt.le)
    (fun h hh => (hX₁min h hh).trans hle)
  refine ⟨Y, hY, lt_of_lt_of_le ?_ hYge⟩
  change min ((X 0).sum (v 0)) ((X 1).sum (v 0)) < min (X₁.sum (v 0)) ((X 1).sum (v 0))
  rw [min_eq_left hle]
  exact lt_min hX₁gt hstrict

-- The second case of the source's reallocation: agents `j` and `k` both value the bundle `0` with
-- their good `g_j`, `g_k` added above the bundle `2` without it. Agent `j` splits the bundles `0`
-- and `2` into two bundles it finds EFX-feasible, at least as valuable to it as the bundle `2`
-- without `g_j`; agent `k` takes the one it prefers, agent `j` the other and agent `0` the bundle
-- `1`. As agent `k`'s valuation is additive, its bundle is worth more to it than the bundle `1`.
-- If agent `0` strongly envies one of the two new bundles, compressing it gives an invariant
-- partition of higher potential.
private theorem exists_isInvariant_caseB (hpos : ∀ i g, 0 < v i g)
    (hno : ¬ ∃ A, IsEFXAllocation v A) {j k : Fin 3} (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k)
    {X : Fin 3 → Finset γ}
    (hX : IsPartitionOf X univ) (hstrict : (X 0).sum (v 0) < (X 1).sum (v 0))
    (hle : (X 0).sum (v 0) ≤ (X 1).sum (v 0)) {gj gk : γ} (hgj : gj ∈ X 2) (hgk : gk ∈ X 2)
    (hBj : ((X 2).erase gj).sum (v j) ≤ (insert gj (X 0)).sum (v j))
    (hBk : ((X 2).erase gk).sum (v k) ≤ (insert gk (X 0)).sum (v k))
    (hj1 : (X 1).sum (v j) < ((X 2).erase gj).sum (v j))
    (hk1 : (X 1).sum (v k) < ((X 2).erase gk).sum (v k)) :
    ∃ Y, IsInvariant v Y ∧ potential v X < potential v Y := by
  have hnn : ∀ i g, 0 ≤ v i g := fun i g => (hpos i g).le
  have hd : ∀ {x : γ} {a b : Fin 3}, x ∈ X a → x ∈ X b → a = b := fun ha hb => hX.eq_of_mem ha hb
  set S := X 0 ∪ X 2
  have hX1S : Disjoint (X 1) S :=
    disjoint_union_right.2 ⟨hX.1 1 0 (by decide), hX.1 1 2 (by decide)⟩
  have hsplit : ∀ {g}, g ∈ X 2 → Disjoint (insert g (X 0)) ((X 2).erase g) ∧
      insert g (X 0) ∪ (X 2).erase g = S := by
    intro g hg
    refine ⟨disjoint_left.2 fun x hx hx2 => ?_, ?_⟩
    · obtain ⟨hxg, hx2⟩ := mem_erase.1 hx2
      rcases mem_insert.1 hx with rfl | hx0
      · exact hxg rfl
      · exact absurd (hd hx0 hx2) (by decide)
    · ext x
      simp only [mem_union, mem_insert, mem_erase, S]
      constructor
      · rintro ((rfl | hx) | ⟨-, hx⟩)
        exacts [Or.inr hg, Or.inl hx, Or.inr hx]
      · rintro (hx | hx)
        · exact Or.inl (Or.inr hx)
        · by_cases hxg : x = g
          · exact Or.inl (Or.inl hxg)
          · exact Or.inr ⟨hxg, hx⟩
  -- agent `j` splits `S`
  obtain ⟨Y, hY, hYf, hYc⟩ := exists_feasible_partition (hpos j)
    (isPartitionOf_pair (hsplit hgj).1 (hsplit hgj).2) (c := ((X 2).erase gj).sum (v j))
    (fun b => by fin_cases b; exacts [hBj, le_rfl])
  -- agent `k` takes the bundle `q` it prefers, agent `j` the other one, `p`
  obtain ⟨q, -, hq⟩ := exists_max_image univ (fun b => (Y b).sum (v k)) univ_nonempty
  obtain ⟨p, hpq⟩ : ∃ p : Fin 2, p ≠ q := ⟨q + 1, by fin_cases q <;> decide⟩
  set P := Y p
  set Q := Y q
  have hPQ : Disjoint P Q := hY.1 p q hpq
  have hPQS : P ∪ Q = S := by
    ext x
    rw [← hY.2]
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro (hx | hx)
      exacts [⟨p, hx⟩, ⟨q, hx⟩]
    · rintro ⟨b, hb⟩
      rcases fin2_cases hpq b with rfl | rfl
      exacts [Or.inl hb, Or.inr hb]
  have hPS : P ⊆ S := hPQS ▸ subset_union_left
  have hQS : Q ⊆ S := hPQS ▸ subset_union_right
  have hQP : ∀ h ∈ Q, (Q.erase h).sum (v j) ≤ P.sum (v j) := hYf p q hpq.symm
  have hcP : ((X 2).erase gj).sum (v j) ≤ P.sum (v j) := hYc p
  have hPk : P.sum (v k) ≤ Q.sum (v k) := hq p (mem_univ p)
  -- agent `k`'s additive valuation: it values `Q` above the bundle `1`
  have hk1Q : (X 1).sum (v k) < Q.sum (v k) := by
    have e1 : P.sum (v k) + Q.sum (v k) = S.sum (v k) := by rw [← sumv_union _ hPQ, hPQS]
    have e2 : (insert gk (X 0)).sum (v k) + ((X 2).erase gk).sum (v k) = S.sum (v k) := by
      rw [← sumv_union _ (hsplit hgk).1, (hsplit hgk).2]
    linarith
  have hT : IsPartitionOf (tri (X 1) P Q) univ := by
    refine isPartitionOf_tri (hX1S.mono_right hPS) (hX1S.mono_right hQS) hPQ ?_
    rw [union_assoc, hPQS]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨b, hb⟩ := hX.mem_iff.1 (mem_univ x)
    simp only [mem_union, S]
    fin_cases b
    exacts [Or.inr (Or.inl hb), Or.inl hb, Or.inr (Or.inr hb)]
  have hfj : Feasible (v j) (tri (X 1) P Q) 1 :=
    feasible_tri_one (fun h _ => (sumv_erase_le (hnn j) _ h).trans ((hj1.trans_le hcP).le))
      hQP
  have hfk : Feasible (v k) (tri (X 1) P Q) 2 :=
    feasible_tri_two (fun h _ => (sumv_erase_le (hnn k) _ h).trans hk1Q.le)
      (fun h _ => (sumv_erase_le (hnn k) _ h).trans hPk)
  have hk12 : k = 1 ∨ k = 2 := by fin_cases k <;> simp_all
  have hj12 : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
  -- the potential of `X` is below agent `0`'s value of the bundle `1`
  have hpot : potential v X < (X 1).sum (v 0) := by
    change min _ _ < _
    rw [min_eq_left hle]
    exact hstrict
  by_cases hf0 : Feasible (v 0) (tri (X 1) P Q) 0
  · exact absurd (exists_isEFXAllocation_of_assign v hT hj hk hjk (b₀ := 0) (b₁ := 1) (b₂ := 2)
      (by decide) (by decide) (by decide) hf0 hfj hfk) hno
  simp only [Feasible, not_forall, not_le] at hf0
  obtain ⟨l, hl, h, hh, hlt⟩ := hf0
  fin_cases l
  · exact absurd rfl hl
  · -- agent `0` strongly envies `P`: compress it, with agent `k` taking the rest
    obtain ⟨Z, hZ, hZge⟩ := exists_isInvariant_compress hpos hT hk12 hlt fun B₀ hB₀ =>
      feasible_tri_two
        (fun h _ => (sumv_erase_le (hnn k) _ h).trans
          (hk1Q.le.trans (sumv_mono (hnn k) subset_union_left)))
        (fun h _ => (sumv_erase_le (hnn k) _ h).trans ((sumv_mono (hnn k) hB₀).trans
          (hPk.trans (sumv_mono (hnn k) subset_union_left))))
    exact ⟨Z, hZ, hpot.trans_le hZge⟩
  · -- agent `0` strongly envies `Q`: compress it, with agent `j` taking the rest
    have hT' : IsPartitionOf (tri (X 1) Q P) univ := by
      obtain ⟨h1, h2, h3, hU⟩ := hT.tri_parts
      refine isPartitionOf_tri h2 h1 h3.symm ?_
      rw [← hU]
      ext x
      simp only [mem_union]
      tauto
    obtain ⟨Z, hZ, hZge⟩ := exists_isInvariant_compress hpos hT' hj12 hlt fun B₀ hB₀ =>
      feasible_tri_two
        (fun h _ => (sumv_erase_le (hnn j) _ h).trans ((hj1.trans_le hcP).le.trans
          (sumv_mono (hnn j) subset_union_left)))
        (fun h hh => (sumv_mono (hnn j) (erase_subset_erase h hB₀)).trans ((hQP h (hB₀ hh)).trans
          (sumv_mono (hnn j) subset_union_left)))
    exact ⟨Z, hZ, hpot.trans_le hZge⟩

-- At an invariant partition from which no EFX allocation can be made, with agent `j` finding the
-- bundle `2` EFX-feasible and agent `0` valuing the bundle `0` at most as much as the bundle `1`,
-- the source's reallocation gives an invariant partition of higher potential.
private theorem exists_isInvariant_lt_of_le (hpos : ∀ i g, 0 < v i g)
    (hnd : ∀ i (S T : Finset γ), S ≠ T → S.sum (v i) ≠ T.sum (v i))
    (hno : ¬ ∃ A, IsEFXAllocation v A) {j k : Fin 3} (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k)
    {X : Fin 3 → Finset γ} (hX : IsPartitionOf X univ) (hX0 : Feasible (v 0) X 0)
    (hX1 : Feasible (v 0) X 1) (hXj : Feasible (v j) X 2)
    (hle : (X 0).sum (v 0) ≤ (X 1).sum (v 0)) :
    ∃ Y, IsInvariant v Y ∧ potential v X < potential v Y := by
  have hnn : ∀ i g, 0 ≤ v i g := fun i g => (hpos i g).le
  have hj12 : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
  have hk12 : k = 1 ∨ k = 2 := by fin_cases k <;> simp_all
  -- agent `k` finds neither of the bundles `0` and `1` EFX-feasible
  have hkb : ∀ b, b ≠ 2 → ¬ Feasible (v k) X b := by
    intro b hb h
    fin_cases b
    · exact hno (exists_isEFXAllocation_of_assign v hX hj hk hjk (b₀ := 1) (b₁ := 2) (b₂ := 0)
        (by decide) (by decide) (by decide) hX1 hXj h)
    · exact hno (exists_isEFXAllocation_of_assign v hX hj hk hjk (b₀ := 0) (b₁ := 2) (b₂ := 1)
        (by decide) (by decide) (by decide) hX0 hXj h)
    · exact hb rfl
  -- nor does agent `j`, as agent `k` would then take the bundle it values most
  have hjb : ∀ b, b ≠ 2 → ¬ Feasible (v j) X b := by
    intro b hb h
    obtain ⟨c, -, hc⟩ := exists_max_image univ (fun c => (X c).sum (v k)) univ_nonempty
    have hkc : Feasible (v k) X c := feasible_of_le (hnn k) fun l => hc l (mem_univ l)
    by_cases hc2 : c = 2
    · subst hc2
      fin_cases b
      · exact hno (exists_isEFXAllocation_of_assign v hX hj hk hjk (b₀ := 1) (b₁ := 0) (b₂ := 2)
          (by decide) (by decide) (by decide) hX1 h hkc)
      · exact hno (exists_isEFXAllocation_of_assign v hX hj hk hjk (b₀ := 0) (b₁ := 1) (b₂ := 2)
          (by decide) (by decide) (by decide) hX0 h hkc)
      · exact hb rfl
    · exact hkb c hc2 hkc
  -- agent `0` values the bundle `0` strictly less than the bundle `1`
  have hstrict : (X 0).sum (v 0) < (X 1).sum (v 0) := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h01 : X 0 = X 1 := by
      by_contra hne
      exact hnd 0 _ _ hne heq
    have he : X 0 = ∅ := by
      have := hX.1 0 1 (by decide)
      rw [← h01] at this
      exact disjoint_self.1 this
    apply hkb 0 (by decide)
    intro l hl h hh
    fin_cases l
    · exact absurd rfl hl
    · change h ∈ X 1 at hh
      rw [← h01, he] at hh
      simp at hh
    · have h2 := hX0 2 (by decide) h hh
      change ((X 2).erase h).sum (v 0) ≤ (X 0).sum (v 0) at h2
      rw [he, sumv_empty] at h2
      change ((X 2).erase h).sum (v k) ≤ (X 0).sum (v k)
      rw [eq_empty_of_val_nonpos (hpos 0) h2, he]
  -- the bundle `2` is not empty
  have hne2 : (X 2).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    apply hjb 0 (by decide)
    intro l hl h hh
    by_cases hl2 : l = 2
    · rw [hl2, he] at hh
      simp at hh
    · have h' := hXj l hl2 h hh
      rw [he, sumv_empty] at h'
      rw [eq_empty_of_val_nonpos (hpos j) h', sumv_empty]
      exact sumv_nonneg (hnn j) _
  -- agents `j` and `k` value the bundle `2` without a suitable good above the bundles `0` and `1`
  have obs : ∀ i, (∀ b, b ≠ 2 → ¬ Feasible (v i) X b) → ∃ g ∈ X 2,
      (X 0).sum (v i) < ((X 2).erase g).sum (v i) ∧
        (X 1).sum (v i) < ((X 2).erase g).sum (v i) := by
    intro i hi
    obtain ⟨g, hg, hgmax⟩ := exists_max_image (X 2) (fun h => ((X 2).erase h).sum (v i)) hne2
    refine ⟨g, hg, ?_⟩
    -- otherwise the bundle among `0` and `1` that `i` values more would be EFX-feasible for `i`
    have key : ∀ c, c ≠ 2 → ((X 2).erase g).sum (v i) ≤ (X c).sum (v i) →
        (∀ c', c' ≠ 2 → (X c').sum (v i) ≤ (X c).sum (v i)) → False := by
      intro c hc hgc hmax
      apply hi c hc
      intro l hl h hh
      by_cases hl2 : l = 2
      · subst hl2
        exact (hgmax h hh).trans hgc
      · exact (sumv_erase_le (hnn i) _ _).trans (hmax l hl2)
    by_contra hcon
    rw [not_and_or, not_lt, not_lt] at hcon
    have hmax01 : ∀ c, c ≠ 2 → (X c).sum (v i) ≤ max ((X 0).sum (v i)) ((X 1).sum (v i)) := by
      intro c hc
      fin_cases c
      exacts [le_max_left _ _, le_max_right _ _, absurd rfl hc]
    rcases le_total ((X 0).sum (v i)) ((X 1).sum (v i)) with h01 | h01
    · refine key 1 (by decide) ?_ fun c' hc' => (hmax01 c' hc').trans (max_le h01 le_rfl)
      rcases hcon with h | h
      exacts [h.trans h01, h]
    · refine key 0 (by decide) ?_ fun c' hc' => (hmax01 c' hc').trans (max_le le_rfl h01)
      rcases hcon with h | h
      exacts [h, h.trans h01]
  obtain ⟨gj, hgj, -, hj1⟩ := obs j hjb
  obtain ⟨gk, hgk, -, hk1⟩ := obs k hkb
  by_cases hAj : (insert gj (X 0)).sum (v j) < ((X 2).erase gj).sum (v j)
  · exact exists_isInvariant_caseA hpos hX hX0 hle hstrict hj12 hgj hAj hj1
  by_cases hAk : (insert gk (X 0)).sum (v k) < ((X 2).erase gk).sum (v k)
  · exact exists_isInvariant_caseA hpos hX hX0 hle hstrict hk12 hgk hAk hk1
  exact exists_isInvariant_caseB hpos hno hj hk hjk hX hstrict hle hgj hgk (not_lt.1 hAj)
    (not_lt.1 hAk) hj1 hk1

-- At an invariant partition from which no EFX allocation can be made, there is an invariant
-- partition of higher potential.
private theorem IsInvariant.exists_lt (hpos : ∀ i g, 0 < v i g)
    (hnd : ∀ i (S T : Finset γ), S ≠ T → S.sum (v i) ≠ T.sum (v i))
    (hno : ¬ ∃ A, IsEFXAllocation v A) {X : Fin 3 → Finset γ} (hX : IsInvariant v X) :
    ∃ Y, IsInvariant v Y ∧ potential v X < potential v Y := by
  obtain ⟨hXp, hX0, hX1, h2⟩ := hX
  suffices H : ∀ X : Fin 3 → Finset γ, IsPartitionOf X univ → Feasible (v 0) X 0 →
      Feasible (v 0) X 1 → (Feasible (v 1) X 2 ∨ Feasible (v 2) X 2) →
      (X 0).sum (v 0) ≤ (X 1).sum (v 0) →
      ∃ Y, IsInvariant v Y ∧ potential v X < potential v Y by
    rcases le_total ((X 0).sum (v 0)) ((X 1).sum (v 0)) with hle | hle
    · exact H X hXp hX0 hX1 h2 hle
    · -- swap the bundles `0` and `1`
      set σ := Equiv.swap (0 : Fin 3) 1
      have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
      have hσ1 : σ 1 = 0 := Equiv.swap_apply_right 0 1
      have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      obtain ⟨Y, hY, hlt⟩ := H (X ∘ σ) (hXp.comp σ.injective)
        (by rw [feasible_comp_iff σ.injective, hσ0]; exact hX1)
        (by rw [feasible_comp_iff σ.injective, hσ1]; exact hX0)
        (by rw [feasible_comp_iff σ.injective, feasible_comp_iff σ.injective, hσ2]; exact h2)
        (by simp only [Function.comp_apply, hσ0, hσ1]; exact hle)
      refine ⟨Y, hY, lt_of_eq_of_lt ?_ hlt⟩
      simp only [potential, Function.comp_apply, hσ0, hσ1, min_comm]
  intro X hXp hX0 hX1 h2 hle
  rcases h2 with h2 | h2
  · exact exists_isInvariant_lt_of_le hpos hnd hno (j := 1) (k := 2) (by decide) (by decide)
      (by decide) hXp hX0 hX1 h2 hle
  · exact exists_isInvariant_lt_of_le hpos hnd hno (j := 2) (k := 1) (by decide) (by decide)
      (by decide) hXp hX0 hX1 h2 hle

-- For three agents with additive valuations that give every good a positive value and distinct
-- sets of goods distinct values, there is an EFX allocation: if there were none, an invariant
-- partition of maximal potential would give one of larger potential.
private theorem exists_isEFXAllocation_of_nondegenerate (hpos : ∀ i g, 0 < v i g)
    (hnd : ∀ i (S T : Finset γ), S ≠ T → S.sum (v i) ≠ T.sum (v i)) :
    ∃ A, IsEFXAllocation v A := by
  classical
  by_contra hno
  have hZ : IsPartitionOf (tri (univ : Finset γ) ∅ ∅) univ :=
    isPartitionOf_tri (disjoint_empty_right _) (disjoint_empty_right _)
      (disjoint_empty_right _) (by simp)
  obtain ⟨Y₀, hY₀, -⟩ := exists_isInvariant_of_le hpos hZ (c := 0)
    fun b => sumv_nonneg (fun g => (hpos 0 g).le) _
  obtain ⟨X, hXC, hmax⟩ := exists_max_image
    ((univ : Finset (Fin 3 → Finset γ)).filter (IsInvariant v)) (potential v)
    ⟨Y₀, mem_filter.2 ⟨mem_univ _, hY₀⟩⟩
  obtain ⟨Y, hY, hlt⟩ := (mem_filter.1 hXC).2.exists_lt hpos hnd hno
  exact (hmax Y (mem_filter.2 ⟨mem_univ _, hY⟩)).not_gt hlt

end ThreeAgents

/-! ### Making an instance non-degenerate -/

section Perturbation

omit [DecidableEq γ] in
-- Some `δ > 0` separates any two distinct values of the same agent.
private theorem exists_gap [Finite γ] (u : Fin 3 → γ → ℝ) : ∃ δ > 0, ∀ i (S T : Finset γ),
    S.sum (u i) < T.sum (u i) → S.sum (u i) + δ ≤ T.sum (u i) := by
  classical
  have := Fintype.ofFinite γ
  set D := (univ : Finset (Fin 3 × Finset γ × Finset γ)).filter
    fun p => p.2.1.sum (u p.1) < p.2.2.sum (u p.1)
  by_cases hD : D.Nonempty
  · obtain ⟨p, hp, hmin⟩ :=
      exists_min_image D (fun p => p.2.2.sum (u p.1) - p.2.1.sum (u p.1)) hD
    have hp' := (mem_filter.1 hp).2
    refine ⟨p.2.2.sum (u p.1) - p.2.1.sum (u p.1), by linarith, fun i S T hST => ?_⟩
    have := hmin (i, S, T) (mem_filter.2 ⟨mem_univ _, hST⟩)
    linarith
  · exact ⟨1, one_pos, fun i S T hST => absurd ⟨(i, S, T), mem_filter.2 ⟨mem_univ _, hST⟩⟩ hD⟩

variable [Fintype γ]

-- The weights `2 ^ e(g)` of the goods, for an enumeration `e` of them.
private noncomputable def weight (g : γ) : ℝ :=
  2 ^ ((Fintype.equivFin γ g : ℕ))

omit [DecidableEq γ] in
private theorem weight_pos (g : γ) : 0 < weight g := by
  unfold weight
  positivity

omit [DecidableEq γ] in
-- Distinct sets of goods have distinct total weights, as their weights are sums of distinct powers
-- of `2`.
private theorem sumv_weight_injective : Function.Injective (fun S : Finset γ => S.sum weight) := by
  classical
  set f : γ ↪ ℕ := (Fintype.equivFin γ).toEmbedding.trans Fin.valEmbedding
  have hval : ∀ S : Finset γ, S.sum weight = ((∑ k ∈ S.map f, 2 ^ k : ℕ) : ℝ) := by
    intro S
    rw [sum_map, Nat.cast_sum]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rfl
  intro S T h
  simp only [hval, Nat.cast_inj] at h
  exact (map_inj (f := f)).1 (Finset.geomSum_injective le_rfl h)

omit [Fintype γ] [DecidableEq γ] in
-- Adding `ε` times the weights to the values, for `ε` small against the gap `δ`, makes the
-- instance non-degenerate and keeps every strict inequality between two sets' values: CGM's
-- perturbation.
private theorem exists_perturbation [Finite γ] (u : Fin 3 → γ → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ w : Fin 3 → γ → ℝ, (∀ i g, 0 < w i g) ∧
      (∀ i (S T : Finset γ), S ≠ T → S.sum (w i) ≠ T.sum (w i)) ∧
      ∀ i (S T : Finset γ), S.sum (w i) ≤ T.sum (w i) → S.sum (u i) ≤ T.sum (u i) := by
  classical
  have := Fintype.ofFinite γ
  obtain ⟨δ, hδ, hgap⟩ := exists_gap u
  set W := (univ : Finset γ).sum weight
  have hW : 0 ≤ W := sumv_nonneg (fun g => (weight_pos g).le) _
  set ε := δ / (2 * (W + 1))
  have hε : 0 < ε := by positivity
  have hεW : ε * W < δ / 2 := by
    have : ε * W = δ / 2 * (W / (W + 1)) := by
      simp only [ε]
      field_simp
    rw [this]
    have : W / (W + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  set w : Fin 3 → γ → ℝ := fun i g => u i g + ε * weight g
  have hw : ∀ i (S : Finset γ), S.sum (w i) = S.sum (u i) + ε * S.sum weight := by
    intro i S
    simp only [w, sum_add_distrib, mul_sum]
  have hbound : ∀ S : Finset γ, 0 ≤ S.sum weight ∧ S.sum weight ≤ W := fun S =>
    ⟨sumv_nonneg (fun g => (weight_pos g).le) S,
      sumv_mono (fun g => (weight_pos g).le) (subset_univ S)⟩
  have hsmall : ∀ S T : Finset γ, ε * S.sum weight - ε * T.sum weight < δ / 2 := by
    intro S T
    have h1 := hbound S
    have h2 := hbound T
    nlinarith
  refine ⟨w, fun i g => by have := hu i g; have := weight_pos g; simp only [w]; positivity,
    fun i S T hST heq => ?_, fun i S T hle => not_lt.1 fun hlt => ?_⟩
  · rw [hw, hw] at heq
    rcases lt_trichotomy (S.sum (u i)) (T.sum (u i)) with h | h | h
    · have := hgap i S T h
      have := hsmall S T
      linarith
    · have : ε * S.sum weight = ε * T.sum weight := by linarith
      exact hST (sumv_weight_injective (mul_left_cancel₀ hε.ne' this))
    · have := hgap i T S h
      have := hsmall T S
      linarith
  · rw [hw, hw] at hle
    have := hgap i T S hlt
    have := hsmall T S
    linarith

end Perturbation

/-! ### The theorem -/

-- For three agents with nonnegative additive valuations there is an EFX allocation.
private theorem exists_isEFXAllocation [Fintype γ] (u : Fin 3 → γ → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ A, IsEFXAllocation u A := by
  obtain ⟨w, hpos, hnd, hmono⟩ := exists_perturbation u hu
  obtain ⟨A, hA, hfeas⟩ := exists_isEFXAllocation_of_nondegenerate hpos hnd
  exact ⟨A, hA, fun i l hl g hg => hmono i _ _ (hfeas i l hl g hg)⟩

-- For three agents with nonnegative additive valuations there is a complete EFX allocation: the
-- three-agent counterpart of `Indivisible.exists_isEFX_fin_two`.
theorem exists_isEFX_fin_three [Fintype γ] (v : Fin 3 → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : γ → Fin 3, Indivisible.IsEFX v A := by
  classical
  obtain ⟨X, hX, hfeas⟩ := exists_isEFXAllocation v hv
  have hex : ∀ g, ∃ b, g ∈ X b := fun g => hX.mem_iff.1 (mem_univ g)
  choose A hA using hex
  have hbundle : ∀ i, Indivisible.bundle A i = X i := fun i => by
    ext g
    simp only [Indivisible.bundle, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h ▸ hA g, fun h => hX.eq_of_mem (hA g) h⟩
  refine ⟨A, fun i j g hg => ?_⟩
  simp only [Indivisible.value, hbundle] at hg ⊢
  by_cases hij : j = i
  · subst hij
    exact sum_le_sum_of_subset_of_nonneg (erase_subset g _) fun x _ _ => hv j x
  · exact hfeas i j hij g hg

open PartialEFXAllocation in
/-- **Complete EFX allocations exist for three additive agents.** Let three agents
$i \in \{0, 1, 2\}$ value the sets of goods of a finite set $\Gamma$ additively: agent $i$ values
each good $g$ at $v_i(g) \ge 0$ and a set $S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$. Then
there is a complete allocation $X = (X_0, X_1, X_2)$, three pairwise disjoint bundles of goods that
together hold every good, that is EFX: $v_i(X_j \setminus \{g\}) \le v_i(X_i)$ for all agents $i$
and $j$ and every good $g \in X_j$.

The proof follows the second source's. First the instance is made non-degenerate, so that every good
has positive value and distinct sets of goods have distinct values. This adds $\varepsilon 2^{e(g)}$
to the values, for an enumeration $e$ of the goods and a small $\varepsilon > 0$, and an EFX
allocation of the new instance is EFX for the original one. Then take, among the partitions of the
goods into three bundles in which agent $0$ finds the first two EFX-feasible and agent $1$ or agent
$2$ finds the third, one maximizing its potential, agent $0$'s smaller value of the first two; a
bundle is EFX-feasible for an agent who values it at least as much as every other bundle without any
one of its goods. If no allocation were EFX, the second source's reallocation, which moves goods out
of the third bundle and re-partitions with one agent's valuation, would give such a partition of
larger potential.

Source's version: the first source proves the theorem (its Theorem 20) by improving partial EFX
allocations step by step (its Corollary 7 and Lemmas 15 and 19). The second source proves it, as its
Theorem 10 under weaker hypotheses, by iterating the reallocation followed here; the proof here
takes a maximizer of the potential instead. The second source's Lemma 4 states that Plaut and
Roughgarden's algorithm turns a partition into one that is EFX for a single valuation, whose least
bundle value is at least the input's, with equality only when the input is already EFX for that
valuation. The reallocation needs only the inequality, which the proof here takes from a partition
minimizing the sum of the squared values. The reduction to non-degenerate instances is the first
source's Lemma 1, which the second source's Lemma 5 extends to monotone valuations.

Source: B. R. Chaudhury, J. Garg and K. Mehlhorn, "EFX exists for three agents", Journal of the ACM
71(1) (2024) (EC 2020); numbering of arXiv:2002.05119v3 (the version read): Lemma 1 and Theorem 20,
which are stated there for three agents with additive valuations of a finite set of goods. H.
Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn and R. Mehta, "EFX: a simpler approach and an
(almost) optimal guarantee via rainbow cycle number", EC 2023; Operations Research 73(2) (2025),
738–751; numbering of arXiv:2205.07638v2 (the version read, titled "EFX allocations: simplifications
and improvements"): Section 4, Lemma 4, which is stated there for a partition of a finite set of
goods into three bundles and one monotone valuation, and Observations 7–9 and Theorem 10, which are
stated there for three agents with monotone valuations of a finite set of goods, one of them
MMS-feasible; and Appendix A, Lemma 5, which is stated there for any number of agents with monotone
valuations of a finite set of goods. -/
theorem exists_isComplete_partialEFXPredicate [Fintype γ]
    (v : ValuationProfile (Fin 3) γ) (hadd : ∀ i S, v.val i S = ∑ g ∈ S, v.val i {g}) :
    ∃ X : PartialAllocation (Fin 3) γ, IsComplete X ∧ (partialEFXPredicate v X).val := by
  set u : Fin 3 → γ → ℝ := fun i g => (v.val i {g} : ℝ)
  have hval : ∀ i (S : Finset γ), S.sum (u i) = (v.val i S : ℝ) := by
    intro i S
    rw [hadd i S, NNReal.coe_sum]
  obtain ⟨A, hA, hfeas⟩ := exists_isEFXAllocation u fun i g => (v.val i {g}).2
  refine ⟨⟨A, fun i j hij => hA.1 i j hij⟩, ?_, (partialEFXPredicate v _).2.2 fun i j g hg => ?_⟩
  · change univ \ univ.biUnion A = ∅
    rw [hA.2, Finset.sdiff_self]
  · change v.val i ((A j).erase g) ≤ v.val i (A i)
    by_cases hij : j = i
    · subst hij
      exact v.2.1 j (erase_subset g (A j))
    · have := hfeas i j hij g hg
      rw [hval, hval] at this
      exact_mod_cast this

end MathlibExt.GameTheory.FairDivision.ThreeAgentEFX

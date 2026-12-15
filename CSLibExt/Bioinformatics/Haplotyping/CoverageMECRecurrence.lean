/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMEC
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Tauto

/-!
# The coverage recurrence for prefix MEC costs

The per-site errors of a grouping, their least value for a fixed group of the rows covering the
site (`columnCost`), and the recurrence of Deng, Cui and Wang for `mecPrefix`: at the first site
it is the column cost, and at each later site the column cost plus the marginal of the previous
site on the shared rows.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC

variable {m n : ℕ} (M : FragmentMatrix m n)

-- The errors of a grouping at one site.
def columnError (j : Fin n) (g : Fin m → Bool) (h₀ h₁ : Fin n → Bool) : ℕ :=
  ∑ r, entryError (M r j) (if g r then h₁ j else h₀ j)

-- The observed entries of the rows of `G` at site `j` that differ from `b`.
def groupErrors (j : Fin n) (G : Finset (Fin m)) (b : Bool) : ℕ :=
  (G.filter fun r => M r j = some (!b)).card

-- The majority allele of the rows of `G` at site `j`, `true` on ties.
def majority (j : Fin n) (G : Finset (Fin m)) : Bool :=
  decide ((G.filter fun r => M r j = some false).card ≤
    (G.filter fun r => M r j = some true).card)

theorem entryError_eq (x : Option Bool) (b : Bool) :
    entryError x b = if x = some (!b) then 1 else 0 := by
  cases x with
  | none => simp [entryError]
  | some a => cases a <;> cases b <;> simp [entryError]

theorem mem_coveringRows_of_isSome {r : Fin m} {j : Fin n} (h : (M r j).isSome) :
    r ∈ coveringRows M j := by
  simp only [coveringRows, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, j, le_rfl, le_rfl, h, h⟩

theorem mem_coveringRows_between {r : Fin m} {a b c : Fin n} (ha : r ∈ coveringRows M a)
    (hb : r ∈ coveringRows M b) (hac : a ≤ c) (hcb : c ≤ b) : r ∈ coveringRows M c := by
  simp only [coveringRows, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  obtain ⟨a₁, -, ha₁, -, hs₁, -⟩ := ha
  obtain ⟨-, b₂, -, hb₂, -, hs₂⟩ := hb
  exact ⟨a₁, b₂, ha₁.trans hac, hcb.trans hb₂, hs₁, hs₂⟩

theorem card_coveringRows_le_coverage (j : Fin n) : (coveringRows M j).card ≤ coverage M :=
  Finset.le_sup (f := fun j => (coveringRows M j).card) (Finset.mem_univ j)

theorem columnError_eq (j : Fin n) (g : Fin m → Bool) (h₀ h₁ : Fin n → Bool) :
    columnError M j g h₀ h₁ = groupErrors M j (restriction g (coveringRows M j)) (h₁ j) +
      groupErrors M j (coveringRows M j \ restriction g (coveringRows M j)) (h₀ j) := by
  have hout : ∀ r ∈ (Finset.univ : Finset (Fin m)), r ∉ coveringRows M j →
      entryError (M r j) (if g r then h₁ j else h₀ j) = 0 := by
    intro r _ hr
    cases hx : M r j with
    | none => rfl
    | some b => exact absurd (mem_coveringRows_of_isSome M (by simp [hx])) hr
  have hsd : coveringRows M j \ restriction g (coveringRows M j) =
      (coveringRows M j).filter (fun r => ¬ g r = true) := by
    ext r
    by_cases hg : g r = true <;> simp [restriction, hg]
  unfold columnError
  rw [← Finset.sum_subset (Finset.subset_univ (coveringRows M j)) hout,
    ← Finset.sum_filter_add_sum_filter_not (coveringRows M j) (fun r => g r = true), hsd,
    groupErrors, groupErrors, restriction, Finset.card_filter, Finset.card_filter]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [ite_eq_left (Finset.mem_filter.mp hr).2, entryError_eq]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [ite_eq_right (Finset.mem_filter.mp hr).2, entryError_eq]

theorem groupErrors_majority (j : Fin n) (G : Finset (Fin m)) :
    groupErrors M j G (majority M j G) = minority M j G := by
  unfold groupErrors majority minority
  by_cases h : (G.filter fun r => M r j = some false).card ≤
      (G.filter fun r => M r j = some true).card
  · simp only [h, decide_true, Bool.not_true]
    omega
  · simp only [h, decide_false, Bool.not_false]
    omega

theorem minority_le_groupErrors (j : Fin n) (G : Finset (Fin m)) (b : Bool) :
    minority M j G ≤ groupErrors M j G b := by
  unfold minority groupErrors
  cases b
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem groupErrors_le_card (j : Fin n) (G : Finset (Fin m)) (b : Bool) :
    groupErrors M j G b ≤ G.card :=
  Finset.card_filter_le _ _

theorem columnCost_le_columnError (j : Fin n) (g : Fin m → Bool) (h₀ h₁ : Fin n → Bool) :
    columnCost M j (restriction g (coveringRows M j)) ≤ columnError M j g h₀ h₁ := by
  rw [columnError_eq, columnCost]
  exact Nat.add_le_add (minority_le_groupErrors M j _ _) (minority_le_groupErrors M j _ _)

theorem columnError_majority (j : Fin n) (g : Fin m → Bool) (h₀ h₁ : Fin n → Bool)
    {P : Finset (Fin m)} (hP : restriction g (coveringRows M j) = P)
    (h1 : h₁ j = majority M j P) (h0 : h₀ j = majority M j (coveringRows M j \ P)) :
    columnError M j g h₀ h₁ = columnCost M j P := by
  rw [columnError_eq, hP, h1, h0, groupErrors_majority, groupErrors_majority, columnCost]

theorem prefixCost_first {i : Fin n} (hi : i.val = 0) (g : Fin m → Bool) (h₀ h₁ : Fin n → Bool) :
    prefixCost M i g h₀ h₁ = columnError M i g h₀ h₁ := by
  have e : (Finset.univ.filter fun j : Fin n => j ≤ i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    constructor <;> intro h <;> omega
  unfold prefixCost
  rw [e, Finset.sum_singleton]
  rfl

theorem prefixCost_succ {i j : Fin n} (hij : j.val = i.val + 1) (g : Fin m → Bool)
    (h₀ h₁ : Fin n → Bool) :
    prefixCost M j g h₀ h₁ = prefixCost M i g h₀ h₁ + columnError M j g h₀ h₁ := by
  have e : (Finset.univ.filter fun k : Fin n => k ≤ j) =
      insert j (Finset.univ.filter fun k : Fin n => k ≤ i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    constructor <;> intro h <;> omega
  have hj : j ∉ (Finset.univ.filter fun k : Fin n => k ≤ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  unfold prefixCost
  rw [e, Finset.sum_insert hj, add_comm]
  rfl

theorem prefixCost_congr (i : Fin n) {g g' : Fin m → Bool} {h₀ h₁ h₀' h₁' : Fin n → Bool}
    (h : ∀ j ≤ i, ∀ r, (M r j).isSome →
      (if g r then h₁ j else h₀ j) = (if g' r then h₁' j else h₀' j)) :
    prefixCost M i g h₀ h₁ = prefixCost M i g' h₀' h₁' := by
  unfold prefixCost
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun r _ => ?_
  have hj' : j ≤ i := (Finset.mem_filter.mp hj).2
  cases hx : M r j with
  | none => rfl
  | some b => rw [h j hj' r (by simp [hx])]

/-! ### The least prefix costs -/

theorem mecPrefix_nonempty {i : Fin n} {P : Finset (Fin m)} (hP : P ⊆ coveringRows M i) :
    {c | ∃ g h₀ h₁, restriction g (coveringRows M i) = P ∧
      prefixCost M i g h₀ h₁ = c}.Nonempty := by
  refine ⟨_, fun r => decide (r ∈ P), fun _ => false, fun _ => false, ?_, rfl⟩
  ext r
  simp only [restriction, Finset.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩

theorem mecPrefix_le (i : Fin n) (g : Fin m → Bool) (h₀ h₁ : Fin n → Bool) :
    mecPrefix M i (restriction g (coveringRows M i)) ≤ prefixCost M i g h₀ h₁ :=
  Nat.sInf_le ⟨g, h₀, h₁, rfl, rfl⟩

theorem exists_mecPrefix_eq {i : Fin n} {P : Finset (Fin m)} (hP : P ⊆ coveringRows M i) :
    ∃ g h₀ h₁, restriction g (coveringRows M i) = P ∧ prefixCost M i g h₀ h₁ = mecPrefix M i P :=
  Nat.sInf_mem (mecPrefix_nonempty M hP)

theorem restriction_decide {i : Fin n} {P : Finset (Fin m)} (hP : P ⊆ coveringRows M i) :
    restriction (fun r => decide (r ∈ P)) (coveringRows M i) = P := by
  ext r
  simp only [restriction, Finset.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩

-- **The first site of the coverage recurrence.** At the first site the least prefix cost of a
-- group of the covering rows is its column cost.
theorem mecPrefix_first {i : Fin n} (hi : i.val = 0) {P : Finset (Fin m)}
    (hP : P ⊆ coveringRows M i) : mecPrefix M i P = columnCost M i P := by
  apply le_antisymm
  · have hmem : prefixCost M i (fun r => decide (r ∈ P)) (fun _ => majority M i (coveringRows M i
    \ P))
        (fun _ => majority M i P) ∈ {c | ∃ g h₀ h₁, restriction g (coveringRows M i) = P ∧
          prefixCost M i g h₀ h₁ = c} :=
      ⟨_, _, _, restriction_decide M hP, rfl⟩
    refine (Nat.sInf_le hmem).trans (le_of_eq ?_)
    rw [prefixCost_first M hi]
    exact columnError_majority M i _ _ _ (restriction_decide M hP) rfl rfl
  · refine le_csInf (mecPrefix_nonempty M hP) ?_
    rintro c ⟨g, h₀, h₁, hg, rfl⟩
    rw [prefixCost_first M hi, ← hg]
    exact columnCost_le_columnError M i g h₀ h₁

theorem marginal_nonempty {i j : Fin n} {Q : Finset (Fin m)} (hQ : Q ⊆ coveringRows M i)
    (hQj : Q ⊆ coveringRows M j) :
    {c | ∃ P : Finset (Fin m), P ⊆ coveringRows M i ∧ P ∩ coveringRows M j = Q ∧
      mecPrefix M i P = c}.Nonempty :=
  ⟨_, Q, hQ, Finset.inter_eq_left.mpr hQj, rfl⟩

-- **The step of the coverage recurrence.** At consecutive sites `i` and `j`, the least
-- prefix cost of a group `P` of the rows covering `j` is its column cost plus the marginal of
-- site `i` on the rows of `P` covering `i`.
theorem mecPrefix_succ {i j : Fin n} (hij : j.val = i.val + 1) {P : Finset (Fin m)}
    (hP : P ⊆ coveringRows M j) :
    mecPrefix M j P = columnCost M j P + marginal M i j (P ∩ coveringRows M i) := by
  have hij' : i ≤ j := by rw [Fin.le_iff_val_le_val]; omega
  apply le_antisymm
  · -- an optimal prefix on the shared rows, extended by majorities at `j`
    obtain ⟨P', ⟨hP'i, hP'j, -⟩, hP'⟩ : ∃ P', (P' ⊆ coveringRows M i ∧
        P' ∩ coveringRows M j = P ∩ coveringRows M i ∧ True) ∧
        mecPrefix M i P' = marginal M i j (P ∩ coveringRows M i) := by
      obtain ⟨P', hP'i, hP'j, he⟩ := Nat.sInf_mem (marginal_nonempty M (i := i) (j := j)
        Finset.inter_subset_right (Finset.inter_subset_left.trans hP))
      exact ⟨P', ⟨hP'i, hP'j, trivial⟩, he⟩
    obtain ⟨g', h₀', h₁', hg', hc'⟩ := exists_mecPrefix_eq M hP'i
    let g : Fin m → Bool := fun r => if r ∈ coveringRows M j then decide (r ∈ P) else g' r
    let h₀ : Fin n → Bool := fun k => if k = j then majority M j (coveringRows M j \ P) else h₀' k
    let h₁ : Fin n → Bool := fun k => if k = j then majority M j P else h₁' k
    have hg : restriction g (coveringRows M j) = P := by
      ext r
      simp only [restriction, Finset.mem_filter, g]
      constructor
      · rintro ⟨hr, h⟩
        simpa [hr] using h
      · intro h
        exact ⟨hP h, by simp [hP h, h]⟩
    have hpre : prefixCost M i g h₀ h₁ = prefixCost M i g' h₀' h₁' := by
      refine prefixCost_congr M i fun k hk r hs => ?_
      have hkj : k ≠ j := fun e => by
        rw [e, Fin.le_iff_val_le_val] at hk
        omega
      simp only [g, h₀, h₁, ite_eq_right hkj]
      by_cases hr : r ∈ coveringRows M j
      · have hri : r ∈ coveringRows M i :=
          mem_coveringRows_between M (mem_coveringRows_of_isSome M hs) hr hk hij'
        rw [ite_eq_left hr]
        have e : decide (r ∈ P) = g' r := by
          have h1 : r ∈ P ↔ r ∈ P ∩ coveringRows M i := by simp [hri]
          have h2 : r ∈ P' ↔ r ∈ P' ∩ coveringRows M j := by simp [hr]
          have h3 : r ∈ P' ↔ g' r = true := by
            rw [← hg']
            simp [restriction, hri]
          rw [hP'j] at h2
          by_cases hp : r ∈ P
          · rw [decide_eq_true hp, eq_comm, ← h3, h2, ← h1]
            exact hp
          · rw [decide_eq_false hp]
            cases hg'r : g' r
            · rfl
            · exact absurd (h1.mpr (h2.mp (h3.mpr hg'r))) hp
        rw [e]
      · rw [ite_eq_right hr]
    have hmem : prefixCost M j g h₀ h₁ ∈ {c | ∃ g h₀ h₁, restriction g (coveringRows M j) = P ∧
        prefixCost M j g h₀ h₁ = c} := ⟨g, h₀, h₁, hg, rfl⟩
    refine (Nat.sInf_le hmem).trans (le_of_eq ?_)
    rw [prefixCost_succ M hij, hpre, hc', hP',
      columnError_majority M j g h₀ h₁ hg (by simp [h₁]) (by simp [h₀]), add_comm]
  · refine le_csInf (mecPrefix_nonempty M hP) ?_
    rintro c ⟨g, h₀, h₁, hg, rfl⟩
    rw [prefixCost_succ M hij, Nat.add_comm (prefixCost M i g h₀ h₁), ← hg]
    refine Nat.add_le_add (columnCost_le_columnError M j g h₀ h₁) ?_
    have hint : restriction g (coveringRows M i) ∩ coveringRows M j =
        restriction g (coveringRows M j) ∩ coveringRows M i := by
      ext r
      simp only [restriction, Finset.mem_inter, Finset.mem_filter]
      tauto
    have hmem : mecPrefix M i (restriction g (coveringRows M i)) ∈ {c | ∃ P' : Finset (Fin m),
        P' ⊆ coveringRows M i ∧ P' ∩ coveringRows M j =
          restriction g (coveringRows M j) ∩ coveringRows M i ∧ mecPrefix M i P' = c} :=
      ⟨restriction g (coveringRows M i), Finset.filter_subset _ _, hint, rfl⟩
    exact (Nat.sInf_le hmem).trans (mecPrefix_le M i g h₀ h₁)

/-! ### Bounds -/

theorem columnError_le_card (j : Fin n) (g : Fin m → Bool) (h₀ h₁ : Fin n → Bool) :
    columnError M j g h₀ h₁ ≤ (coveringRows M j).card := by
  rw [columnError_eq]
  have hsub : restriction g (coveringRows M j) ⊆ coveringRows M j := Finset.filter_subset _ _
  have := Finset.card_sdiff_add_card_eq_card hsub
  have h1 := groupErrors_le_card M j (restriction g (coveringRows M j)) (h₁ j)
  have h2 := groupErrors_le_card M j (coveringRows M j \ restriction g (coveringRows M j)) (h₀ j)
  omega

theorem prefixCost_le (i : Fin n) (g : Fin m → Bool) (h₀ h₁ : Fin n → Bool) :
    prefixCost M i g h₀ h₁ ≤ (i.val + 1) * coverage M := by
  have hcard : (Finset.univ.filter fun j : Fin n => j ≤ i).card ≤ i.val + 1 := by
    calc (Finset.univ.filter fun j : Fin n => j ≤ i).card
        ≤ (Finset.range (i.val + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun j => j.val) (fun j hj => ?_)
            (fun a _ b _ h => Fin.ext h)
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
            Fin.le_iff_val_le_val] at hj
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
      _ = i.val + 1 := Finset.card_range _
  calc prefixCost M i g h₀ h₁ = ∑ j with j ≤ i, columnError M j g h₀ h₁ := rfl
    _ ≤ ∑ j with j ≤ i, coverage M := Finset.sum_le_sum fun j _ =>
        (columnError_le_card M j g h₀ h₁).trans (card_coveringRows_le_coverage M j)
    _ = (Finset.univ.filter fun j : Fin n => j ≤ i).card * coverage M := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (i.val + 1) * coverage M := Nat.mul_le_mul_right _ hcard

theorem mecPrefix_le_of_subset (i : Fin n) {P : Finset (Fin m)} (hP : P ⊆ coveringRows M i) :
    mecPrefix M i P ≤ (i.val + 1) * coverage M := by
  obtain ⟨g, h₀, h₁, -, hc⟩ := exists_mecPrefix_eq M hP
  rw [← hc]
  exact prefixCost_le M i g h₀ h₁

end Cslib.Bioinformatics.Haplotyping.CoverageMEC

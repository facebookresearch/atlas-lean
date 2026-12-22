/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Seed capital with uncertain project participation -/

@[expose] public section
namespace MathlibExt.GameTheory.DropoutProofSeed
open Finset

/-- **Cash feasibility of a proposed execution order.** Participant $i$ needs deposit
$c_i$ available up front. At completion the deposit returns together with net gain
$g_i$, funding later participants. A dropout removes both its deposit requirement and
its future gain. The sponsor can choose the order after seeing which participants stay.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, considers individual
alternatives to a joint arrangement. The sequential financing constraint is defined here. -/
def runs (c g : ℕ → ℝ) : List ℕ → ℝ → Prop
  | [], _ => True
  | i::L, B => c i≤B ∧ runs c g L (B + g i)

/-- **One worst prefix deletion per participant certifies every dropout scenario.**
Order the projects by weakly increasing deposits; gains are arbitrary nonnegative
amounts. For each position $j$, delete up to $k$ earlier projects with greatest total
gain. These tests can be selected in advance, independently of the seed budget. A
budget funds some actual order for every set of at most $k$ departures exactly when
each deposit can be paid after those worst prefix deletions. Necessity permits any
reordering of survivors, including moving a later participant before the tested one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares participation
alternatives. The robust cash tests and executable orders are derived here. -/
theorem finance (n k : ℕ) (c g : ℕ → ℝ) (sorted : Monotone c) (gain : ∀ i, 0 ≤ g i) :
    ∃ K : ℕ → Finset ℕ, (∀ j, K j ⊆ range j ∧ (K j).card≤k ∧
      ∀ T : Finset ℕ, T ⊆ range j → T.card≤k → (∑ i ∈ T, g i) ≤ ∑ i ∈ K j, g i) ∧
      ∀ B : ℝ, ((∀ D : Finset ℕ, D ⊆ range n → D.card≤k →
        ∃ L : List ℕ, L.Nodup ∧ L.toFinset=range n \ D ∧ runs c g L B) ↔
        ∀ j<n, c j≤B+∑ i ∈ range j \ K j, g i) := by
  have pick j : ∃ R : Finset ℕ, R ⊆ range j ∧ R.card≤k ∧
      ∀ T : Finset ℕ, T ⊆ range j → T.card≤k → (∑ i ∈ T, g i) ≤ ∑ i ∈ R, g i := by
    let opts := (range j).powerset.filter (fun T => T.card≤k)
    have ne : opts.Nonempty := ⟨∅, by simp [opts]⟩
    obtain ⟨R, hr, top⟩ := opts.exists_max_image (fun T => ∑ i ∈ T, g i) ne
    have ok : R ⊆ range j ∧ R.card≤k := by simpa [opts] using hr
    exact ⟨R, ok.1, ok.2, fun T sub size => top T (by simp [opts, sub, size])⟩
  choose K hsub hcount hmax using pick
  have spec j := And.intro (hsub j) (And.intro (hcount j) (hmax j))
  refine ⟨K, spec, ?_⟩; intro B
  have cut (L : List ℕ) (j : ℕ) (b : ℝ) (nd : L.Nodup) (ord : runs c g L b)
      (live : ∃ i ∈ L, j ≤ i) : c j≤b+∑ i ∈ L.toFinset.filter (fun i => i < j), g i := by
    induction L generalizing b with
    | nil => simp at live
    | cons i L ih =>
      rcases List.nodup_cons.mp nd with ⟨abs, d⟩; rcases ord with ⟨first, rest⟩
      by_cases small : i<j
      · have ex : ∃ u ∈ L, j≤u := by
          obtain ⟨u, h, x⟩ := live; rcases List.mem_cons.mp h with eq|l
          · subst u; omega
          · exact ⟨u, l, x⟩
        have z := ih (b + g i) d rest ex
        simp only [List.toFinset_cons, filter_insert, small, ite_true]
        rw [sum_insert (by simp [abs])]; linarith only [z]
      · exact (sorted (le_of_not_gt small)).trans (first.trans
          (le_add_of_nonneg_right (sum_nonneg fun i _ => gain i)))
  have extend (L : List ℕ) (i : ℕ) (b : ℝ) (nd : L.Nodup) (ok : runs c g L b)
      (cash : c i≤b+∑ j ∈ L.toFinset, g j) : runs c g (L++[i]) b := by
    induction L generalizing b with
    | nil => exact ⟨by simpa using cash, trivial⟩
    | cons j L ih =>
      rcases List.nodup_cons.mp nd with ⟨abs, d⟩; refine ⟨ok.1, ih _ d ok.2 ?_⟩
      simp only [List.toFinset_cons, sum_insert (by simpa using abs : j ∉ L.toFinset)] at cash
      linarith only [cash]
  constructor
  · intro cover j jn
    have sub : K j ⊆ range n := fun i hi =>
      mem_range.mpr ((mem_range.mp ((spec j).1 hi)).trans jn)
    have size := (spec j).2.1
    obtain ⟨L, nd, sz, ex⟩ := cover (K j) sub size
    have jmem : j ∈ L.toFinset := by
      rw [sz]
      exact mem_sdiff.mpr ⟨mem_range.mpr jn, fun h =>
        (Nat.lt_irrefl j) (mem_range.mp ((spec j).1 h))⟩
    have z := cut L j B nd ex ⟨j, List.mem_toFinset.mp jmem, le_rfl⟩
    have filt : L.toFinset.filter (fun i => i < j)=range j \ K j := by
      rw [sz]; ext i; simp only [mem_filter, mem_sdiff, mem_range]
      exact ⟨fun z => ⟨z.2, z.1.2⟩, fun z => ⟨⟨z.1.trans jn, z.2⟩, z.1⟩⟩
    rw [filt] at z; exact z
  · intro check D _ size
    have solve m (mn : m≤n) : ∃ L : List ℕ, L.Nodup ∧ L.toFinset=range m \ D ∧ runs c g L B := by
      induction m with
      | zero => exact ⟨[], by simp, by simp, trivial⟩
      | succ m ih =>
        obtain ⟨L, nd, set, ex⟩ := ih (by omega); by_cases off : m ∈ D
        · refine ⟨L, nd, ?_, ex⟩; rw [set]; ext i; simp only [mem_sdiff, mem_range]
          by_cases e : i=m
          · subst i; simp [off]
          · have v : i<m + 1 ↔ i<m := by omega
            rw [v]
        · let T := range m ∩ D
          have ts : T ⊆ range m := inter_subset_left
          have tsize : T.card≤k :=
            (card_le_card (inter_subset_right (s₁ := range m) (s₂ := D))).trans size
          have bad := (spec m).2.2 T ts tsize
          have big := sum_sdiff ((spec m).1) (f := g); have keep := sum_sdiff ts (f := g)
          have same : range m \ T=range m \ D := by ext i; simp [T]
          rw [same] at keep; have price := check m (by omega)
          have cash : c m≤B+∑ j ∈ L.toFinset, g j := by
            rw [set]; linarith only [bad, big, keep, price]
          have absent : m ∉ L := by
            intro h; have v := List.mem_toFinset.mpr h; rw [set] at v
            exact (Nat.lt_irrefl _) (mem_range.mp (mem_sdiff.mp v).1)
          refine ⟨L++[m], ?_, ?_, extend L m B nd ex cash⟩
          · apply List.nodup_append.mpr
            refine ⟨nd, by simp, ?_⟩
            intro a ha b hb eq; have bm : b=m := by simpa using hb
            exact absent (by simpa only [← bm,← eq] using ha)
          · ext i
            simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, mem_sdiff, mem_range]
            have iff : i ∈ L ↔ i<m ∧ i ∉ D := by rw [← List.mem_toFinset, set]; simp
            rw [iff]; by_cases eq : i=m
            · subst i; simp [off]
            · have v : i<m + 1 ↔ i<m := by omega
              simp [eq, v]
    exact solve n le_rfl

end MathlibExt.GameTheory.DropoutProofSeed

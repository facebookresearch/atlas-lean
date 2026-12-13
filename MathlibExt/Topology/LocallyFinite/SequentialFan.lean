/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.LocallyFinite.CompactTest
public import Mathlib.Topology.Order
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic

/-! # Compact-finite rows in a Fréchet–Urysohn fan -/

public section

open Set Filter Function Topology

namespace FiniteFamilyTest

private abbrev pt (i k : ℕ) : Option (ℕ × ℕ) := some (i, k)

/-- **The topology of the countable sequential fan.**
Adjoin one tip to the pairs $(i,k)$ of natural numbers. Every pair is isolated. A set containing
the tip is open exactly when, for every row $i$, it contains $(i,k)$ for all sufficiently large
$k$. The cutoff may depend on the row.

Source: The role of compact subsets in testing a locally finite family is addressed in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.8x, p. 103. The fan is a comparison space here, not the subject of that
exercise. -/
@[expose, instance_reducible]
def fanTopology : TopologicalSpace (Option (ℕ × ℕ)) :=
  nhdsAdjoint none (⨆ i, map (fun k : ℕ ↦ some (i, k)) atTop)

attribute [local instance] fanTopology

private lemma row_tendsto (i : ℕ) : Tendsto (pt i) atTop (𝓝 none) := by
  rw [show 𝓝 (none : Option (ℕ × ℕ)) = pure none ⊔ ⨆ j, map (pt j) atTop from
    nhds_nhdsAdjoint_same _ _]
  exact (le_iSup (fun j ↦ map (pt j) atTop) i).trans le_sup_right

private lemma sparse_closed {S : Set (Option (ℕ × ℕ))}
    (h : ∀ i, {k | pt i k ∈ S}.Finite) : IsClosed S := by
  apply isOpen_compl_iff.mp
  change none ∈ Sᶜ → Sᶜ ∈ ⨆ i, map (pt i) atTop
  intro _
  apply Filter.mem_iSup.mpr
  intro i
  change {k | pt i k ∈ S}ᶜ ∈ (atTop : Filter ℕ)
  rw [← Nat.cofinite_eq_atTop]
  exact (h i).compl_mem_cofinite

private lemma point_open (p : ℕ × ℕ) : IsOpen ({some p} : Set (Option (ℕ × ℕ))) :=
  isOpen_singleton_nhdsAdjoint _ (by simp)

private lemma point_clopen (p : ℕ × ℕ) : IsClopen ({some p} : Set (Option (ℕ × ℕ))) := by
  refine ⟨sparse_closed (fun i ↦ ?_), point_open _⟩
  exact (finite_singleton p.2).subset fun k hk ↦ congrArg Prod.snd (Option.some.inj hk)

private lemma discrete_away {K : Set (Option (ℕ × ℕ))} (hx : none ∉ K) : IsDiscrete K := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro (_ | p) hp
  · exact (hx hp).elim
  · exact ⟨{some p}, point_open p, by simp [hp]⟩

/-- **Separation and sequential closure in the countable fan.**
The countable sequential fan is Hausdorff and Fréchet–Urysohn: for every subset and every point
in its closure, some sequence in the subset converges to that point.

Source: Derived here for comparison with the compact-set implication posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.8x, p. 103. That problem does not discuss the fan. -/
theorem fan_separation : T2Space (Option (ℕ × ℕ)) ∧ FrechetUrysohnSpace (Option (ℕ × ℕ)) := by
  constructor
  · constructor
    rintro (_ | p) (_ | q) h
    · exact (h rfl).elim
    · exact ⟨_, _, (point_clopen q).compl.isOpen, point_open q, by simp, rfl, disjoint_compl_left⟩
    · exact ⟨_, _, point_open p, (point_clopen p).compl.isOpen, rfl, by simp, disjoint_compl_right⟩
    · exact ⟨_, _, point_open p, (point_clopen p).compl.isOpen,
        rfl, Ne.symm h, disjoint_compl_right⟩
  · constructor
    intro S x hx
    by_cases hm : x ∈ S
    · exact ⟨fun _ ↦ x, fun _ ↦ hm, tendsto_const_nhds⟩
    cases x with
    | some p =>
      obtain ⟨_, e, hs⟩ := mem_closure_iff.mp hx _ (point_open p) rfl
      exact (hm ((mem_singleton_iff.mp e) ▸ hs)).elim
    | none =>
      have ex : ∃ i, {k | pt i k ∈ S}.Infinite := by
        by_contra! he; exact hm ((sparse_closed he).closure_eq ▸ hx)
      obtain ⟨i, hi⟩ := ex
      obtain ⟨v, hv, hS⟩ := exists_seq_forall_of_frequently
        (Nat.frequently_atTop_iff_infinite.mpr hi)
      exact ⟨fun n ↦ pt i (v n), hS, (row_tendsto i).comp hv⟩

private lemma finite_rows {K : Set (Option (ℕ × ℕ))} (hc : IsCompact K) :
    {i | (range (pt i) ∩ K).Nonempty}.Finite := by
  classical
  let R := {i | (range (pt i) ∩ K).Nonempty}
  have hit (i : R) : ∃ k, pt i k ∈ K := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := i.property; exact ⟨k, hk⟩
  choose k hk using hit
  let g (i : R) := pt i (k i)
  have inj : Injective g := fun i j e ↦ Subtype.ext (congrArg Prod.fst (Option.some.inj e))
  have away : none ∉ range g := by rintro ⟨i, h⟩; cases h
  have closed : IsClosed (range g) := by
    apply sparse_closed
    intro j
    by_cases hj : j ∈ R
    · apply (finite_singleton (k ⟨j, hj⟩)).subset
      rintro n ⟨i, e⟩
      have h := Option.some.inj e
      have hi : i = ⟨j, hj⟩ := Subtype.ext (congrArg Prod.fst h)
      exact (hi ▸ congrArg Prod.snd h).symm
    · refine finite_empty.subset (fun n hn ↦ ?_)
      obtain ⟨i, e⟩ := hn
      have eq : i.val = j := congrArg Prod.fst (Option.some.inj e)
      exact (hj (eq ▸ i.prop)).elim
  have small := (hc.of_isClosed_subset closed (range_subset_iff.mpr hk)).finite (discrete_away away)
  exact finite_coe_iff.mp ((finite_range_iff inj).mp small)

/-- **Compact sets in the countable sequential fan.**
A compact subset meets only finitely many punctured rows. Among subsets containing the tip,
this condition is also sufficient. A subset missing the tip is compact exactly when it is finite.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.8x, p. 103, on compact sets and locally finite families. -/
theorem fan_compact_iff (K : Set (Option (ℕ × ℕ))) : IsCompact K ↔
    {i | (range (fun k : ℕ ↦ some (i, k)) ∩ K).Nonempty}.Finite ∧ (none ∉ K → K.Finite) := by
  refine ⟨fun hc ↦ ⟨finite_rows hc, fun hn ↦ hc.finite (discrete_away hn)⟩, ?_⟩
  rintro ⟨hr, hf⟩
  by_cases ht : none ∈ K
  · have hclosed : IsClosed K := isOpen_compl_iff.mp (fun h ↦ (h ht).elim)
    have hc := hr.isCompact_biUnion fun i _ ↦ (row_tendsto i).isCompact_insert_range
    refine (hc.insert none).of_isClosed_subset hclosed ?_
    rintro (_ | ⟨i, k⟩) hx
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, ⟨_, mem_range_self k, hx⟩, Or.inr (mem_range_self k)⟩)
  · exact (hf ht).isCompact

/-- **The punctured rows of the sequential fan pass all compact tests.**
Every compact subset of the countable sequential fan meets finitely many punctured rows,
but the family of punctured rows is not locally finite at its common limiting tip.

Source: The implication from local finiteness to finite incidence with compact sets is posed
as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.8x, p. 103. The counterexample to its converse is derived here. -/
theorem fan_rows : let A := fun i ↦ range (fun k : ℕ ↦ some (i, k))
    (∀ K, IsCompact K → {i : ℕ | (A i ∩ K).Nonempty}.Finite) ∧
      ∀ U ∈ 𝓝 (none : Option (ℕ × ℕ)), {i | (A i ∩ U).Nonempty}.Infinite := by
  refine ⟨fun _ ↦ finite_rows, fun U hU ↦ ?_⟩
  have allRows (i : ℕ) : (range (pt i) ∩ U).Nonempty := by
    obtain ⟨k, hk⟩ := ((row_tendsto i).eventually_mem hU).exists
    exact ⟨_, mem_range_self k, hk⟩
  simpa only [show {i | (range (pt i) ∩ U).Nonempty} = univ from univ_subset_iff.mp
    (fun i _ ↦ allRows i)] using (infinite_univ : (univ : Set ℕ).Infinite)

end FiniteFamilyTest

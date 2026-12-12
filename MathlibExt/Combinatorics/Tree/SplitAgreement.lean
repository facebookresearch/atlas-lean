/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra

/-! # Agreement of restricted split systems

A split is stored by one of its two sides; a tree supplies both orientations. Restriction to a
set of taxa just intersects each side with that set. Empty and full sides are retained, so that
restricting from one set of taxa to a smaller one does not need special cases.
-/

@[expose] public section

namespace SplitAgreement

/-- A forest on `Y` with at most `k` blocks for the indexed oriented split systems `K`: a coloring
of `Y` by `Fin k` such that on each occupied color every side in each system has the same trace as
some side in every other system. In each system any two occupied colors must be separated by one
oriented split. Only active taxa are colored. For tree splits the first condition compares
suppressed topologies and the second separates the spanning subtrees.

Sources: split formulation of Definition 1 of Kelk, Meuwese and van Iersel, JGAA 30 (2026),
doi:10.7155/jgaa.v30i1.3194; empty colors represent unused blocks. -/
def FeasibleOn {X I : Type*} (K : I → Finset (Finset X)) (Y : Finset X) (k : ℕ) : Prop :=
  ∃ c : Y → Fin k,
    (∀ i j b, (∃ x, c x = b) → ∀ A ∈ K i, ∃ B ∈ K j,
      ∀ x : Y, c x = b → (x.val ∈ A ↔ x.val ∈ B)) ∧
    ∀ i b d, b ≠ d → (∃ x, c x = b) → (∃ x, c x = d) →
      ∃ A ∈ K i, ∀ x : Y, (c x = b → x.val ∈ A) ∧ (c x = d → x.val ∉ A)

/-- Increasing the block bound from `k` to `l ≥ k` preserves feasibility on any set of active
taxa, for every family of split systems, even if the active set or some split system is empty.

Sources: derived here from the at-most-block bound in Definition 1 of Kelk, Meuwese and van
Iersel, JGAA 30 (2026). -/
theorem FeasibleOn.mono_bound {X I : Type*} {K : I → Finset (Finset X)} {Y : Finset X}
    {k l : ℕ} (h : FeasibleOn K Y k) (hkl : k ≤ l) : FeasibleOn K Y l := by
  obtain ⟨c, hm, hs⟩ := h
  let f : Fin k → Fin l := fun b => b.castLE hkl
  have hf : Function.Injective f := fun _ _ he => Fin.ext (congrArg (fun t : Fin l => t.val) he)
  refine ⟨fun x => f (c x), ?_, ?_⟩
  · rintro i j _ ⟨x, rfl⟩ A hA
    obtain ⟨B, hB, he⟩ := hm i j (c x) ⟨x, rfl⟩ A hA
    exact ⟨B, hB, fun y hy => he y (hf hy)⟩
  · rintro i _ _ hne ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨A, hA, he⟩ := hs i (c x) (c y) (fun hxy => hne (congrArg f hxy)) ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨A, hA, fun z => ⟨fun hz => (he z).1 (hf hz), fun hz => (he z).2 (hf hz)⟩⟩

/-- Restricting the active taxa from `Y` to a subset `Z` preserves feasibility with the same bound
`k`, for every indexed family of split systems.

Sources: split formulation of Observation 1 of Kelk, Meuwese and van Iersel, JGAA 30 (2026). -/
theorem FeasibleOn.mono_taxa {X I : Type*} {K : I → Finset (Finset X)} {Y Z : Finset X}
    {k : ℕ} (h : FeasibleOn K Y k) (hZY : Z ⊆ Y) : FeasibleOn K Z k := by
  obtain ⟨c, hm, hs⟩ := h
  let e : Z → Y := fun x => ⟨x.val, hZY x.property⟩
  refine ⟨fun x => c (e x), fun i j b hb A hA => ?_, fun i b d hbd hb hd => ?_⟩
  · obtain ⟨x, hx⟩ := hb
    obtain ⟨B, hB, he⟩ := hm i j b ⟨e x, hx⟩ A hA
    exact ⟨B, hB, fun x => he (e x)⟩
  · obtain ⟨x, hx⟩ := hb
    obtain ⟨y, hy⟩ := hd
    obtain ⟨A, hA, he⟩ := hs i b d hbd ⟨e x, hx⟩ ⟨e y, hy⟩
    exact ⟨A, hA, fun z => he (e z)⟩

/-- At most one block is feasible on an empty active set without any condition on the indexed
split systems. On a nonempty active set this bound is feasible exactly when every side in each
system has a matching trace on the active taxa in every other system.

Sources: derived here from the split formulation of Definition 1 of Kelk, Meuwese and van
Iersel, JGAA 30 (2026). -/
theorem feasibleOn_one_iff {X I : Type*} (K : I → Finset (Finset X)) (Y : Finset X) :
    FeasibleOn K Y 1 ↔ (Y.Nonempty → ∀ i j, ∀ A ∈ K i, ∃ B ∈ K j, ∀ x ∈ Y, (x ∈ A ↔ x ∈ B)) := by
  constructor
  · rintro ⟨c, hm, -⟩ ⟨y, hy⟩ i j A hA
    obtain ⟨B, hB, he⟩ := hm i j 0 ⟨⟨y, hy⟩, Subsingleton.elim _ _⟩ A hA
    exact ⟨B, hB, fun x hx => he ⟨x, hx⟩ (Subsingleton.elim _ _)⟩
  · intro h
    refine ⟨fun _ => 0, ?_, fun _ _ _ hne => (hne (Subsingleton.elim _ _)).elim⟩
    rintro i j _ ⟨y, -⟩ A hA
    obtain ⟨B, hB, he⟩ := h ⟨y.val, y.property⟩ i j A hA
    exact ⟨B, hB, fun x _ => he x.val x.property⟩

/-- A map `p` into the active taxa preserves feasibility in both directions if pulling any
side back along the map gives a side of the same system, and every side changed by that
pullback is shared by all systems. Full to reduced restricts a coloring; reduced to full extends
it by coloring each taxon by its representative. The hypotheses concern individual sides, not
forests.

Sources: derived here as a split-system lemma for the subtree reduction in Kelk, Meuwese and
van Iersel, JGAA 30 (2026), Lemma 1. -/
theorem feasibleOn_retract_iff {X I : Type*} [Fintype X] [DecidableEq X]
    (K : I → Finset (Finset X)) (Y : Finset X) (p : X → X) (hp : ∀ x, p x ∈ Y)
    (hside : ∀ i, ∀ A ∈ K i, Finset.univ.filter (fun x => p x ∈ A) ∈ K i)
    (hcommon : ∀ i, ∀ A ∈ K i, (∃ x, ¬ (x ∈ A ↔ p x ∈ A)) → ∀ j, A ∈ K j) (k : ℕ) :
    FeasibleOn K Y k ↔ FeasibleOn K Finset.univ k := by
  refine ⟨?_, fun h => h.mono_taxa (Finset.subset_univ _)⟩
  rintro ⟨c, hm, hs⟩
  let e : ↥(Finset.univ : Finset X) → Y := fun x => ⟨p x.val, hp x.val⟩
  refine ⟨fun x => c (e x), fun i j b hb A hA => ?_, fun i b d hbd hb hd => ?_⟩
  · by_cases h : ∀ x, x ∈ A ↔ p x ∈ A
    · obtain ⟨y, hy⟩ := hb
      obtain ⟨B, hB, he⟩ := hm i j b ⟨e y, hy⟩ A hA
      exact ⟨_, hside j B hB, fun x hx => (h x).trans ((he (e x) hx).trans (by simp [e]))⟩
    · obtain ⟨x, hx⟩ := not_forall.mp h
      exact ⟨A, hcommon i A hA ⟨x, hx⟩ j, fun _ _ => Iff.rfl⟩
  · obtain ⟨x, hx⟩ := hb
    obtain ⟨y, hy⟩ := hd
    obtain ⟨B, hB, he⟩ := hs i b d hbd ⟨e x, hx⟩ ⟨e y, hy⟩
    exact ⟨_, hside i B hB, fun z => by simpa [e] using he (e z)⟩

end SplitAgreement

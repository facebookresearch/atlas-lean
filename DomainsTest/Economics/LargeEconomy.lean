/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.LargeEconomy
/-! Tests for large economies with agent and characteristic spaces. -/

namespace Domains.Economics.LargeEconomy.Tests

open MeasureTheory MathlibExt.Economics

variable {ℓ : ℕ}

private lemma mem_graph (R : MonotonicPreference ℓ) (x y : Fin ℓ → ℝ) :
    (x, y) ∈ R.graph ↔ ∃ (hx : 0 ≤ x) (hy : 0 ≤ y), R.toPreference.R ⟨y, hy⟩ ⟨x, hx⟩ := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a.2, b.2, hab⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), h, rfl⟩

-- Each graph is a monotonic preference relation on `ℝ^ℓ_+` in Hildenbrand's sense: a nonempty
-- closed subset of `ℝ^ℓ × ℝ^ℓ`, reflexive and complete on its consumption set `ℝ^ℓ_+`,
-- transitive and monotonic.
example (R : MonotonicPreference ℓ) :
    R.graph.Nonempty ∧ IsClosed R.graph ∧
      (∀ x y, (x, y) ∈ R.graph → (x, x) ∈ R.graph ∧ (y, y) ∈ R.graph) ∧
      (∀ x y, (x, x) ∈ R.graph → (y, y) ∈ R.graph → (x, y) ∈ R.graph ∨ (y, x) ∈ R.graph) ∧
      (∀ x y z, (x, y) ∈ R.graph → (y, z) ∈ R.graph → (x, z) ∈ R.graph) ∧
      (∀ x, (x, x) ∈ R.graph ↔ 0 ≤ x) ∧
      ∀ x y, 0 ≤ x → x ≤ y → x ≠ y → (x, y) ∈ R.graph ∧ (y, x) ∉ R.graph := by
  have hrefl : ∀ a : Commodity ℓ, R.toPreference.R a a := fun a =>
    (R.toPreference.complete a a).elim id id
  refine ⟨⟨(0, 0), (mem_graph R 0 0).2 ⟨le_rfl, le_rfl, hrefl _⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : Topology.IsClosedEmbedding (Prod.map (Subtype.val : Commodity ℓ → Fin ℓ → ℝ)
        (Subtype.val : Commodity ℓ → Fin ℓ → ℝ)) :=
      isClosed_Ici.isClosedEmbedding_subtypeVal.prodMap isClosed_Ici.isClosedEmbedding_subtypeVal
    exact he.isClosedMap _ R.isClosed_graph
  · intro x y h
    obtain ⟨hx, hy, -⟩ := (mem_graph R x y).1 h
    exact ⟨(mem_graph R x x).2 ⟨hx, hx, hrefl _⟩, (mem_graph R y y).2 ⟨hy, hy, hrefl _⟩⟩
  · intro x y hx hy
    obtain ⟨hx, -, -⟩ := (mem_graph R x x).1 hx
    obtain ⟨hy, -, -⟩ := (mem_graph R y y).1 hy
    rcases R.toPreference.complete ⟨y, hy⟩ ⟨x, hx⟩ with h | h
    · exact Or.inl ((mem_graph R x y).2 ⟨hx, hy, h⟩)
    · exact Or.inr ((mem_graph R y x).2 ⟨hy, hx, h⟩)
  · intro x y z hxy hyz
    obtain ⟨hx, hy, h1⟩ := (mem_graph R x y).1 hxy
    obtain ⟨_, hz, h2⟩ := (mem_graph R y z).1 hyz
    exact (mem_graph R x z).2 ⟨hx, hz, R.toPreference.trans h2 h1⟩
  · intro x
    exact ⟨fun h => ((mem_graph R x x).1 h).1, fun hx => (mem_graph R x x).2 ⟨hx, hx, hrefl _⟩⟩
  · intro x y hx hxy hne
    have hy : 0 ≤ y := hx.trans hxy
    have hs := R.strictPref_of_lt ⟨x, hx⟩ ⟨y, hy⟩ hxy (fun h => hne (congrArg Subtype.val h))
    refine ⟨(mem_graph R x y).2 ⟨hx, hy, hs.1⟩, fun h => hs.2 ?_⟩
    obtain ⟨_, _, h⟩ := (mem_graph R y x).1 h
    exact h

-- Conversely, each such set is a graph: the set of its relation on `ℝ^ℓ_+`.
example (S : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ))) (hS : IsClosed S)
    (hrefl : ∀ x y, (x, y) ∈ S → (x, x) ∈ S ∧ (y, y) ∈ S)
    (hcomp : ∀ x y, (x, x) ∈ S → (y, y) ∈ S → (x, y) ∈ S ∨ (y, x) ∈ S)
    (htrans : ∀ x y z, (x, y) ∈ S → (y, z) ∈ S → (x, z) ∈ S)
    (hcons : ∀ x, (x, x) ∈ S ↔ 0 ≤ x)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → x ≠ y → (x, y) ∈ S ∧ (y, x) ∉ S) :
    ∃ R : MonotonicPreference ℓ, R.graph = S := by
  let R : MonotonicPreference ℓ :=
    { toPreference :=
        { R := fun a b => ((b : Fin ℓ → ℝ), (a : Fin ℓ → ℝ)) ∈ S
          complete := fun a b =>
            (hcomp b a ((hcons b).2 b.2) ((hcons a).2 a.2)).elim Or.inl Or.inr
          trans := fun h1 h2 => htrans _ _ _ h2 h1 }
      isClosed_graph := hS.preimage (by fun_prop)
      strictPref_of_lt := fun a b hab hne =>
        hmono a b a.2 hab (fun h => hne (Subtype.ext h)) }
  refine ⟨R, Set.ext fun ⟨x, y⟩ => ?_⟩
  rw [mem_graph]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨(hcons x).1 (hrefl x y h).1, (hcons y).1 (hrefl x y h).2, h⟩

/-- Total quantity as a monotonic preference relation: `x ≿ y` when `∑ y ≤ ∑ x`. -/
def sumPreference (ℓ : ℕ) : MonotonicPreference ℓ where
  toPreference :=
    { R := fun x y => ∑ i, (y : Fin ℓ → ℝ) i ≤ ∑ i, (x : Fin ℓ → ℝ) i
      complete := fun _ _ => le_total _ _
      trans := fun h1 h2 => h2.trans h1 }
  isClosed_graph := isClosed_le (by fun_prop) (by fun_prop)
  strictPref_of_lt x y hle hne := by
    refine ⟨Finset.sum_le_sum fun i _ => hle i, fun h => hne (Subtype.ext ?_)⟩
    exact funext fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).1
      (le_antisymm (Finset.sum_le_sum fun i _ => hle i) h) i (Finset.mem_univ i)

-- With total-quantity preferences, a single agent's endowment is a Walrasian allocation at
-- equal prices.
example (e : Commodity 2) :
    IsWalrasianAllocation (Measure.dirac ())
      (fun _ => ((⟨sumPreference 2, e⟩ : MonotonicPreference 2 × Commodity 2) :
        Characteristics 2)) (fun _ => e) := by
  refine ⟨measurable_const, integrable_const _, fun _ => 1, fun _ => zero_le_one, ?_,
    Filter.Eventually.of_forall fun _ => ?_, rfl⟩
  · intro h
    simpa using congrFun h 0
  · refine ⟨⟨e.2, le_of_eq rfl⟩, fun x hx hs => hs.2 ?_⟩
    obtain ⟨-, hx⟩ := hx
    simpa [Characteristics.pref, Characteristics.endowment, sumPreference, dotProduct] using hx

end Domains.Economics.LargeEconomy.Tests

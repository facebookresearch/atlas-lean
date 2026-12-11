/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Prod

/-!
# The acyclic obstruction to directed expander partitions

The suffix of a topological order starting at an arc's head has no outgoing arc. If both
endpoints belong to one cluster, this cut has positive volume on both sides inside that
cluster, even if the cluster also contains isolated vertices.
-/

public section

namespace Digraph

open Finset

variable {V E K : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq K]

omit [Fintype E] in
private theorem splits_arc (s t : E → V) (A : Finset E) {e : E} (he : e ∈ A)
    (rank : V → ℕ) (hforward : ∀ a ∈ A, rank (s a) < rank (t a)) :
    ∃ S : Finset V, (A.filter fun a ↦ t a ∈ S).Nonempty ∧
      (A.filter fun a ↦ s a ∈ Sᶜ).Nonempty ∧ (A.filter fun a ↦ s a ∈ S ∧ t a ∉ S) = ∅ := by
  let S := univ.filter fun v ↦ rank (t e) ≤ rank v
  have memS (v : V) : v ∈ S ↔ rank (t e) ≤ rank v := by simp [S]
  refine ⟨S, ⟨e, mem_filter.mpr ⟨he, (memS _).mpr le_rfl⟩⟩,
    ⟨e, mem_filter.mpr ⟨he, mem_compl.mpr (fun hs ↦ (hforward e he).not_ge ((memS _).mp hs))⟩⟩,
    filter_eq_empty_iff.mpr ?_⟩
  rintro a ha ⟨hs, ht⟩
  exact ht ((memS _).mpr (((memS _).mp hs).trans (hforward a ha).le))

omit [DecidableEq V] in
private theorem ordered_arc_count (s t : E → V) (σ : V ≃ Fin (Fintype.card V))
    (hforward : ∀ e, σ (s e) < σ (t e)) (hinj : Function.Injective fun e ↦ (s e, t e))
    (hcomplete : ∀ x y : V, x ≠ y → ∃ e, (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)) :
    Fintype.card E = (Fintype.card V).choose 2 := by
  let U := (univ : Finset (Fin (Fintype.card V)))
  have hcard : (univ : Finset E).card = ((U ×ˢ U).filter fun p ↦ p.1 < p.2).card := by
    apply card_bij (fun e _ ↦ (σ (s e), σ (t e)))
    · intro e _; simp [U, hforward]
    · intro e _ f _ h
      exact hinj (Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h)))
    · rintro ⟨i, j⟩ h
      have hij : i < j := (mem_filter.mp h).2
      obtain ⟨e, hf | hb⟩ := hcomplete (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij.ne)
      · exact ⟨e, mem_univ _, by simp [hf.1, hf.2]⟩
      · have hback := hforward e
        simp only [hb.1, hb.2, Equiv.apply_symm_apply] at hback
        exact (hij.asymm hback).elim
  simpa [card_product_filter_lt, U] using hcard

/-- **Acyclic obstruction to directed expander partitions.** In a finite acyclic digraph with
$m$ arcs, partition the vertices into clusters. Suppose that within each cluster the number of
arcs leaving either side of every cut is at least $\phi>0$ times the lesser of the two volumes.
Volume counts arc ends of the induced subgraph, with multiplicity. Then every arc joins distinct
clusters: all $m$ arcs cross the partition. For a transitive tournament on $n$ vertices this
count is $\binom n2$.

Source: A. L. Sulser and M. Probst Gutenberg, *Near-Optimal Algorithm for Directed Expander
Decompositions*, ICALP 2025, [§1, after Definition 1, p. 132:2](https://doi.org/10.4230/LIPIcs.ICALP.2025.132).
The observation after Definition 1 says that acyclicity forces singleton clusters, so every edge
crosses. The induced arc-end volumes here allow nonsingleton edgeless clusters. The crossing
conclusion under this convention and the exact transitive-tournament count are not stated in
the cited passage and are proved here. -/
theorem acyclic_expander_partition (s t : E → V) (part : V → K) {φ : ℝ} (hφ : 0 < φ)
    (hdag : (⟨fun u v ↦ ∃ e, s e = u ∧ t e = v⟩ : Digraph V).IsAcyclic)
    (hexp : ∀ k : K, ∀ S : Finset V,
      let A := univ.filter fun e ↦ part (s e) = k ∧ part (t e) = k
      let vol (U : Finset V) := (A.filter fun e ↦ s e ∈ U).card + (A.filter fun e ↦ t e ∈ U).card
      φ * min (vol S : ℝ) (vol Sᶜ : ℝ) ≤ ((A.filter fun e ↦ s e ∈ S ∧ t e ∉ S).card : ℝ)) :
    let cross := univ.filter fun e ↦ part (s e) ≠ part (t e)
    (∀ e, part (s e) ≠ part (t e)) ∧ cross.card = Fintype.card E ∧
    (Function.Injective (fun e ↦ (s e, t e)) →
      (∀ x y : V, x ≠ y → ∃ e, (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)) →
      cross.card = (Fintype.card V).choose 2) := by
  obtain ⟨σ, hσ⟩ := hdag.exists_isTopologicalOrder
  have forward (e : E) : σ (s e) < σ (t e) := hσ ⟨e, rfl, rfl⟩
  have crosses (e : E) : part (s e) ≠ part (t e) := by
    intro same
    let k := part (s e)
    let A := univ.filter fun a ↦ part (s a) = k ∧ part (t a) = k
    have he : e ∈ A := mem_filter.mpr ⟨mem_univ _, rfl, same.symm⟩
    obtain ⟨S, ht, hs, hzero⟩ := splits_arc s t A he (fun v ↦ (σ v).val) (fun a _ ↦ forward a)
    let vol (U : Finset V) := (A.filter fun a ↦ s a ∈ U).card + (A.filter fun a ↦ t a ∈ U).card
    have p₁ : 0 < vol S := Nat.add_pos_right _ (card_pos.mpr ht)
    have p₂ : 0 < vol Sᶜ := Nat.add_pos_left (card_pos.mpr hs) _
    have pos := mul_pos hφ (lt_min (Nat.cast_pos.mpr p₁) (Nat.cast_pos.mpr p₂))
    have bound := hexp k S
    change φ * min (vol S : ℝ) (vol Sᶜ : ℝ) ≤ ((A.filter fun a ↦ s a ∈ S ∧ t a ∉ S).card : ℝ)
      at bound
    rw [hzero, card_empty, Nat.cast_zero] at bound
    exact pos.not_ge bound
  let cross := univ.filter fun e ↦ part (s e) ≠ part (t e)
  have hc : cross.card = Fintype.card E := by simp [cross, crosses]
  exact ⟨crosses, hc, fun hinj hcomplete ↦
    hc.trans (ordered_arc_count s t σ forward hinj hcomplete)⟩

end Digraph

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TightNetworkClasses
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.Basic

/-!
# Finiteness and the maximal-closed-subclass criterion

Auxiliary vertex names are compressed into a finite set, so the cardinalities in the
proportions are finite under (P2).

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.2 and 3.1.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Phylogenetics.ClosedNetworkClasses

private abbrev Code (K n : ℕ) :=
  Fin K × Finset (Fin K) × Finset (Fin K × Fin K) × Finset (Fin K × Fin (n + 1))

private noncomputable def encode (a : Presentation) {K : ℕ}
    (e : {v // v ∈ a.val.vertices} ↪ Fin K) (n : ℕ) : Code K n := by
  classical
  exact ⟨e ⟨a.val.root, a.property.root_mem⟩,
    Finset.univ.filter (fun x => x ∈ Set.range e),
    Finset.univ.filter (fun p => ∃ u v, e u = p.1 ∧ e v = p.2 ∧ (u.val, v.val) ∈ a.val.arcs),
    Finset.univ.filter (fun p => ∃ v, e v = p.1 ∧ (v.val, p.2.val) ∈ a.val.labels)⟩

private theorem labelIso_of_encode_eq {a b : Presentation} {K n : ℕ}
    {e : {v // v ∈ a.val.vertices} ↪ Fin K} {f : {v // v ∈ b.val.vertices} ↪ Fin K}
    (ha : a.val.leafSet ⊆ Finset.Icc 1 n) (hb : b.val.leafSet ⊆ Finset.Icc 1 n)
    (he : encode a e n = encode b f n) : LabelIso a b := by
  classical
  have h₂ := congrArg (fun c : Code K n => c.2.1) he
  have hrange : Set.range e = Set.range f := by
    ext x
    have h := Finset.ext_iff.mp h₂ x
    simpa only [encode, Finset.mem_filter, Finset.mem_univ, true_and] using h
  let transfer : Set.range e ≃ Set.range f :=
    { toFun := fun y => ⟨y.val, hrange ▸ y.property⟩
      invFun := fun y => ⟨y.val, hrange.symm ▸ y.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let σ := (Equiv.ofInjective e e.injective).trans
    (transfer.trans (Equiv.ofInjective f f.injective).symm)
  have hσ (v : {v // v ∈ a.val.vertices}) : f (σ v) = e v := by
    have h := (Equiv.ofInjective f f.injective).apply_symm_apply
      (transfer ((Equiv.ofInjective e e.injective) v))
    exact congrArg Subtype.val h
  have hroot : (σ ⟨a.val.root, a.property.root_mem⟩).val = b.val.root := by
    have h : e ⟨a.val.root, a.property.root_mem⟩ = f ⟨b.val.root, b.property.root_mem⟩ :=
      congrArg (fun c : Code K n => c.1) he
    exact congrArg Subtype.val (f.injective ((hσ _).trans h))
  have h₃ := congrArg (fun c : Code K n => c.2.2.1) he
  have h₄ := congrArg (fun c : Code K n => c.2.2.2) he
  refine ⟨⟨σ, hroot, ?_⟩, ?_⟩
  · intro u v
    have h := Finset.ext_iff.mp h₃ (e u, e v)
    simp only [encode, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [← hσ u, ← hσ v] at h
    constructor
    · intro hh
      obtain ⟨x, y, hx, hy, hxy⟩ := h.mpr ⟨σ u, σ v, rfl, rfl, hh⟩
      rw [hσ, e.injective.eq_iff] at hx hy
      rwa [hx, hy] at hxy
    · intro hh
      obtain ⟨x, y, hx, hy, hxy⟩ := h.mp ⟨u, v, (hσ u).symm, (hσ v).symm, hh⟩
      rw [f.injective.eq_iff] at hx hy
      rwa [hx, hy] at hxy
  · intro v i
    by_cases hi : i < n + 1
    · have h := Finset.ext_iff.mp h₄ (e v, ⟨i, hi⟩)
      simp only [encode, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [← hσ v] at h
      constructor
      · intro hv
        obtain ⟨x, hx, hxi⟩ := h.mpr ⟨σ v, rfl, hv⟩
        rw [hσ, e.injective.eq_iff] at hx
        rwa [hx] at hxi
      · intro hv
        obtain ⟨x, hx, hxi⟩ := h.mp ⟨v, (hσ v).symm, hv⟩
        rw [f.injective.eq_iff] at hx
        rwa [hx] at hxi
    · have hnot (g : GraphData) (hg : g.leafSet ⊆ Finset.Icc 1 n) (x : ℕ) :
          (x, i) ∉ g.labels := by
        intro h
        have : i ∈ g.leafSet := Finset.mem_image_of_mem Prod.snd h
        exact hi (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hg this)).2)
      exact iff_of_false (hnot b.val hb _) (hnot a.val ha _)

/-- Under the vertex bound (P2), the slice with leaf labels in `[n]` is finite.

Derived here by injecting label-preserving isomorphism classes into finite codes.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2. -/
theorem finite_below {C : Set Network} (hC : HasVertexBound C) (n : ℕ) :
    Set.Finite (below C n) := by
  classical
  obtain ⟨bound, hbound⟩ := hC
  let K := ∑ j ∈ Finset.range (n + 1), bound j
  have hrep (x : below C n) : ∃ a : Presentation, a.network = x.val := Quotient.exists_rep x.val
  choose rep hrep using hrep
  have hlabels (x : below C n) : (rep x).val.leafSet ⊆ Finset.Icc 1 n := by
    change (rep x).network.leafSet ⊆ _
    rw [hrep]
    exact x.property.2
  have hcard (x : below C n) : (rep x).val.vertices.card ≤ K := by
    have hl := Finset.card_le_card (hlabels x)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hl
    have hk : bound (rep x).val.leafSet.card ≤ K := by
      apply Finset.single_le_sum (f := bound) (fun _ _ => Nat.zero_le _)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
    have hv := hbound x.val x.property.1
    rw [← hrep x] at hv
    exact hv.trans hk
  let emb (x : below C n) : {v // v ∈ (rep x).val.vertices} ↪ Fin K :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa using hcard x))
  have hInj : Function.Injective (fun x : below C n => encode (rep x) (emb x) n) := by
    intro x y h
    have hxy : (rep x).network = (rep y).network :=
      Quotient.sound (labelIso_of_encode_eq (hlabels x) (hlabels y) h)
    exact Subtype.ext ((hrep x).symm.trans (hxy.trans (hrep y)))
  let _ : Finite (below C n) := Finite.of_injective _ hInj
  exact Set.toFinite _

/-- For an ambient class satisfying (P1) and (P2) but not itself closed,
tightness is equivalent to its largest closed subclass having vanishing relative size.

Derived here by bounding the proportion of each closed subclass by that of the
closed core, using the finite slices supplied by (P2).

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §3.1. -/
theorem tight_iff_closedCore_limit {N : Set Network} (hr : RelabelClosed N)
    (hb : HasVertexBound N) (hn : ¬ IsClosedClass N) :
    IsTight N ↔ Tendsto (proportion (closedCore N) N) atTop (𝓝 0) := by
  have hc := closedCore_isClosedClass hb
  constructor
  · intro ht
    rcases ht.2.2 (closedCore N) hc.1 hc.2 with h | h
    · exact False.elim (hn (h ▸ hc.2))
    · exact h
  · intro h
    refine ⟨hr, hb, fun C hCN hC => Or.inr ?_⟩
    have hsub := subset_closedCore hCN hC
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · intro n
      unfold proportion
      positivity
    · intro n
      unfold proportion
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.card_mono ((finite_below hb n).subset Set.inter_subset_right)
        (Set.inter_subset_inter_left _ hsub)

end Domains.Biology.Phylogenetics.ClosedNetworkClasses

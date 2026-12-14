/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Clopen
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-! # Compact-frontier cuts and clopen traces on the Stone–Čech remainder -/

public noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped unitInterval

namespace RemainderCuts

variable {X : Type*} [TopologicalSpace X]
local notation "η" => (stoneCechUnit (α := X))
local notation "R(" X ")" => ((range (stoneCechUnit : X → StoneCech X))ᶜ : Set (StoneCech X))

/-- **Trace of a set at infinity.**

The trace on the Stone–Čech remainder consists of those points outside the image of the
space that belong to the closure of the image of the given set. No openness or boundary
condition is imposed on that set.

Source: Trace defined here. D. S. Lipham, [*Compactification of cut-point spaces*](https://arxiv.org/pdf/1909.10646v1),
§1.1, p. 3, for the compactification and remainder terminology. -/
@[expose]
def trace (A : Set X) : Set R(X) := Subtype.val ⁻¹' closure (η '' A)

private lemma mono {A B : Set X} (sub : A ⊆ B) : trace A ⊆ trace B :=
  preimage_mono (closure_mono (image_mono sub))

private lemma union (A B : Set X) : trace (A ∪ B) = trace A ∪ trace B := by
  simp only [trace, image_union, closure_union, preimage_union]

private lemma all (A : Set X) : trace A ∪ trace Aᶜ = univ := by
  rw [← union, union_compl_self]; simp [trace, denseRange_stoneCechUnit.closure_range]

/-- **The overlap of opposite closures is exactly the closure of the frontier.**

Inside the Stone–Čech compactification the closures of a set's image and of its
complement's image meet exactly in the closure of the image of the original frontier.

Source: Identity derived here. D. S. Lipham, [*Compactification of cut-point spaces*](https://arxiv.org/pdf/1909.10646v1),
§3, preliminary separation fact before Theorem 3.1, p. 4, states the splitting of open
pieces in the Stone–Čech compactification for Tychonoff spaces. -/
theorem overlap (A : Set X) : closure (η '' A) ∩ closure (η '' Aᶜ) = closure (η '' frontier A) := by
  classical
  refine subset_antisymm ?_ (subset_inter (closure_minimal ?_ isClosed_closure)
    (closure_minimal ?_ isClosed_closure))
  · rintro p ⟨ha, hb⟩; by_contra miss
    obtain ⟨g, h₀, h₁, bound⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      (isClosed_singleton (x := p)) (disjoint_singleton_right.mpr miss)
    -- A continuous weight vanishing on the frontier can be switched off across the cut.
    let h := A.indicator (fun x ↦ g (η x))
    have ch : Continuous h := continuous_indicator (fun x hx ↦ h₀ (subset_closure ⟨x, hx, rfl⟩))
      (g.continuous.comp continuous_stoneCechUnit).continuousOn
    have ih (x) : h x ∈ I := by by_cases hx : x ∈ A <;> simp [h, hx, bound]
    let w (x : X) : I := ⟨h x, ih x⟩
    have cw : Continuous w := ch.subtype_mk _
    let G (z : StoneCech X) := (stoneCechExtend cw z).val
    have cg : Continuous G := continuous_subtype_val.comp (continuous_stoneCechExtend cw)
    have same : closure (η '' A) ⊆ {z | G z = g z} := by
      apply closure_minimal _ (isClosed_eq cg g.continuous); rintro _ ⟨x, hx, rfl⟩
      simp [G, w, h, hx]
    have null : closure (η '' Aᶜ) ⊆ {z | G z = 0} := by
      apply closure_minimal _ (isClosed_eq cg continuous_const); rintro _ ⟨x, hx, rfl⟩
      change (stoneCechExtend cw (η x)).val = 0
      rw [stoneCechExtend_stoneCechUnit]; exact (show h x = (0 : ℝ) from
        indicator_of_notMem (show x ∉ A from hx) _)
    have gp : g p = 1 := h₁ (mem_singleton p)
    have s : G p = g p := same ha; have n : G p = 0 := null hb; linarith
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_image continuous_stoneCechUnit.continuousAt (frontier_subset_closure hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_image continuous_stoneCechUnit.continuousAt
      (frontier_subset_closure (frontier_compl A ▸ hx))

private lemma no_trace [T35Space X] (A : Set X) : trace A = ∅ ↔ IsCompact (closure A) := by
  have e : IsEmbedding η := isEmbedding_stoneCechUnit
  have clo := e.isInducing.closure_eq_preimage_closure_image A
  constructor
  · intro t
    have sub : closure (η '' A) ⊆ range η := fun p hp ↦ by
      by_contra out
      exact (t ▸ (show (⟨p, out⟩ : R(X)) ∈ trace A from hp) : _ ∈ (∅ : Set R(X))).elim
    apply e.isCompact_iff.mpr; rw [clo, image_preimage_eq_of_subset sub]
    exact isClosed_closure.isCompact
  · intro co; apply eq_empty_iff_forall_notMem.mpr; intro p hp
    have z : p.val ∈ η '' closure A := closure_minimal (image_mono subset_closure)
      (co.image e.continuous).isClosed hp
    exact p.prop (image_subset_range _ _ z)

/-- **When opposite remainder traces really are complementary.**

In a Tychonoff space the frontier of a subset is compact if and only if the traces of the
subset and its complement on the Stone–Čech remainder are disjoint. In that case each
trace is clopen and the two traces are complements of one another.

Source: Criterion derived here using the Stone–Čech splitting considered by D. S. Lipham,
[*Compactification of cut-point spaces*](https://arxiv.org/pdf/1909.10646v1), §3, p. 4.
For the classical Freudenthal compact-boundary separation property see §1.1, p. 3. -/
theorem complementary [T35Space X] (A : Set X) :
    (IsCompact (frontier A) ↔ Disjoint (trace A) (trace Aᶜ)) ∧
    (IsCompact (frontier A) → IsClopen (trace A) ∧ trace Aᶜ = (trace A)ᶜ) := by
  have eq : trace A ∩ trace Aᶜ = trace (frontier A) := by
    change _ ⁻¹' (closure (η '' A) ∩ closure (η '' Aᶜ)) = _; rw [overlap]; rfl
  have iff : Disjoint (trace A) (trace Aᶜ) ↔ IsCompact (frontier A) := by
    rw [disjoint_iff_inter_eq_empty, eq, no_trace, isClosed_frontier.closure_eq]
  refine ⟨iff.symm, fun h ↦ ?_⟩
  have d := iff.mpr h; have c : trace Aᶜ = (trace A)ᶜ := by
    ext p; constructor
    · intro hp ha; exact disjoint_left.mp d ha hp
    · intro hp; exact (show p ∈ trace A ∪ trace Aᶜ from all A ▸ mem_univ p).resolve_left hp
  refine ⟨⟨isClosed_closure.preimage continuous_subtype_val, ?_⟩, c⟩
  have hc : IsClosed (trace Aᶜ) := isClosed_closure.preimage continuous_subtype_val
  exact isClosed_compl_iff.mp (c ▸ hc)

/-- **Inclusion of traces is inclusion off a compact set.**

For subsets $A,B$ of a Tychonoff space, if $B$ has compact frontier then the remainder
trace of $A$ is contained in that of $B$ exactly when the closure of $A\setminus B$ in
the original space is compact. No frontier assumption on $A$ is required.

Source: Order test derived here. D. S. Lipham,
[*Compactification of cut-point spaces*](https://arxiv.org/pdf/1909.10646v1), §1.1, p. 3,
for the classical compact-boundary separation property of the Freudenthal compactification. -/
theorem trace_le [T35Space X] (A B : Set X) (b : IsCompact (frontier B)) :
    trace A ⊆ trace B ↔ IsCompact (closure (A \ B)) := by
  rw [← no_trace]; constructor
  · intro le; apply eq_empty_iff_forall_notMem.mpr; intro p hp
    exact disjoint_left.mp ((complementary B).1.mp b) (le (mono sdiff_subset hp))
      (mono (show A \ B ⊆ Bᶜ from fun _ h ↦ h.2) hp)
  · intro eq; have sub : A ⊆ (A \ B) ∪ B := by grind
    exact (mono sub).trans (by rw [union, eq, empty_union])

end RemainderCuts

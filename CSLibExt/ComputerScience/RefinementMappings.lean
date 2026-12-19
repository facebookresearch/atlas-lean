/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.Stutter
import CSLibExt.Foundations.Semantics.LTS.RefinementMapping

/-!
# Refinement mappings prove implementation

For specifications in the Abadi–Lamport framework, a state space is a set of
visible/internal pairs, and a specification combines a state machine (initial states and a
next-state relation) with a supplementary property. This module provides the set `M ∩ L` of
runs of such a specification, the externally visible property it defines (closed under adding
and removing stuttering steps), and the proof that a refinement mapping from one specification
to another witnesses implementation: containment of the visible properties. The proof goes
through a private general form that does not need the stutter-invariance hypotheses.

## Main results

- `Cslib.AbadiLamport.specificationProperty`: the runs `M ∩ L` of a specification.
- `Cslib.AbadiLamport.visibleProperty`: the visible property of a specification.
- `Cslib.AbadiLamport.refinementMapping_implements`: refinement mappings prove implementation.
- `Cslib.AbadiLamport.mem_specificationProperty_iff` and
  `Cslib.AbadiLamport.mem_visibleProperty_iff`: membership characterizations for importing
  modules, preserving the definitions' hidden bodies.

## References

- M. Abadi and L. Lamport, "The existence of refinement mappings", Proceedings of the
  Third Annual Symposium on Logic in Computer Science (LICS 1988), Section 2, conditions R1–R4
  and Proposition 1; journal version, Theoretical Computer Science 82(2):253–284, 1991.
-/

public section

namespace Cslib.AbadiLamport

/-- The set `M ∩ L` of runs of a state machine with initial states `F`, next-state relation `N`,
and supplementary runs `L`: the machine behaviors `Cslib.LTS.MachineBehavior N F` intersected
with `L`. Here `L` is an arbitrary set of infinite runs; it is a supplementary property in the
paper's sense only under the stutter-invariance hypothesis of `refinementMapping_implements`. -/
def specificationProperty {E I : Type*} (states : Set (E × I)) (F : Set states)
    (N : states → states → Prop) (L : Set (ℕ → states)) : Set (ℕ → states) :=
  {σ | Cslib.LTS.MachineBehavior N F ⟨σ⟩} ∩ L

/-- The visible projection of a specification's runs, closed under adding and removing
stuttering steps: a visible behavior `v` is admitted when some run in
`specificationProperty` projects to a word stutter equivalent to `v`
(`Cslib.LTL.Word.StutterEquiv Eq`). The equivalence is witnessed by matching positive finite
constant blocks; the blocks can also represent a constant visible projection.
Here `L` is an arbitrary set of runs; see
`refinementMapping_implements` for the stutter-invariance hypothesis that makes it a
specification property in the paper's sense. -/
def visibleProperty {E I : Type*} (states : Set (E × I)) (F : Set states)
    (N : states → states → Prop) (L : Set (ℕ → states)) : Set (ℕ → E) :=
  {v | ∃ σ ∈ specificationProperty states F N L,
    Cslib.LTL.Word.StutterEquiv Eq ⟨fun i => (σ i).val.1⟩ ⟨v⟩}

/-- **Refinement mappings prove implementation, from `R1`–`R4` alone.** For specifications
with a common visible state type and possibly different internal state types, a refinement
mapping preserves visible components (R1), maps initial states to initial states (R2), maps
each next-state step to a next-state step or equal states (R3), and maps every behavior in
the source property `M₁ ∩ L₁` into the target supplementary property `L₂` (R4). Then the
source's externally visible property is contained in the target's: every source run maps to
a target run with the same visible projection. This is the general form of
`Cslib.AbadiLamport.refinementMapping_implements`, whose stutter-invariance hypotheses follow
the source's definition of a specification. -/
private theorem refinementMapping_implements_general {E I₁ I₂ : Type*}
    (states₁ : Set (E × I₁)) (states₂ : Set (E × I₂)) (F₁ : Set states₁) (F₂ : Set states₂)
    (N₁ : states₁ → states₁ → Prop) (N₂ : states₂ → states₂ → Prop)
    (L₁ : Set (ℕ → states₁)) (L₂ : Set (ℕ → states₂)) (f : states₁ → states₂)
    (hR1 : ∀ s, (f s).val.1 = s.val.1)
    (hR2 : ∀ s, s ∈ F₁ → f s ∈ F₂)
    (hR3 : ∀ s t, N₁ s t → N₂ (f s) (f t) ∨ f s = f t)
    (hR4 : ∀ σ, σ ∈ specificationProperty states₁ F₁ N₁ L₁ → (f ∘ σ) ∈ L₂) :
    visibleProperty states₁ F₁ N₁ L₁ ⊆ visibleProperty states₂ F₂ N₂ L₂ := by
  intro v hv
  obtain ⟨σ, hσ, hse⟩ := hv
  have hbeh := hσ.1
  have hstep : ∀ {s t : states₁}, N₁ s t → N₂ (f s) (f t) ∨ f t = f s :=
    fun h => (hR3 _ _ h).imp id Eq.symm
  have hbeh₂ : Cslib.LTS.MachineBehavior N₂ F₂ ⟨f ∘ σ⟩ :=
    Cslib.LTS.refmap_sound_total f hR2 hstep hbeh
  have hfun : (fun i => ((f ∘ σ) i).val.1) = fun i => (σ i).val.1 :=
    funext fun i => hR1 (σ i)
  refine ⟨f ∘ σ, ⟨hbeh₂, hR4 σ hσ⟩, ?_⟩
  rw [hfun]
  exact hse

-- `hL₁` and `hL₂` are unused: they come from the source's statement of a specification,
-- while the proof needs only R1–R4.
set_option linter.unusedVariables false in
/-- **Refinement mappings prove implementation.** For specifications with a common visible
state type and possibly different internal state types, where each supplementary set `Lᵢ` is a
property in the paper's sense — membership is invariant under stutter-equivalence `Eq` on its
full state space (Abadi–Lamport §2.2–§2.3) — a refinement mapping preserves visible components
(R1), maps initial states to initial states (R2), maps each next-state step to a next-state step
or equal states (R3), and maps every behavior in the source property `M₁ ∩ L₁` into the target
supplementary property `L₂` (R4). Then the source's externally visible property, including
closure under adding and removing stuttering steps, is contained in the target's.

Source: M. Abadi and L. Lamport, "The existence of refinement mappings", Proceedings of the
Third Annual Symposium on Logic in Computer Science (LICS 1988), Section 2, conditions R1–R4
and Proposition 1; journal version, Theoretical Computer Science 82(2):253–284, 1991. -/
public theorem refinementMapping_implements {E I₁ I₂ : Type*}
    (states₁ : Set (E × I₁)) (states₂ : Set (E × I₂)) (F₁ : Set states₁) (F₂ : Set states₂)
    (N₁ : states₁ → states₁ → Prop) (N₂ : states₂ → states₂ → Prop)
    (L₁ : Set (ℕ → states₁)) (L₂ : Set (ℕ → states₂)) (f : states₁ → states₂)
    (hL₁ : ∀ σ τ : ℕ → states₁,
      Cslib.LTL.Word.StutterEquiv Eq ⟨σ⟩ ⟨τ⟩ → (σ ∈ L₁ ↔ τ ∈ L₁))
    (hL₂ : ∀ σ τ : ℕ → states₂,
      Cslib.LTL.Word.StutterEquiv Eq ⟨σ⟩ ⟨τ⟩ → (σ ∈ L₂ ↔ τ ∈ L₂))
    (hR1 : ∀ s, (f s).val.1 = s.val.1)
    (hR2 : ∀ s, s ∈ F₁ → f s ∈ F₂)
    (hR3 : ∀ s t, N₁ s t → N₂ (f s) (f t) ∨ f s = f t)
    (hR4 : ∀ σ, σ ∈ specificationProperty states₁ F₁ N₁ L₁ → (f ∘ σ) ∈ L₂) :
    visibleProperty states₁ F₁ N₁ L₁ ⊆ visibleProperty states₂ F₂ N₂ L₂ :=
  refinementMapping_implements_general states₁ states₂ F₁ F₂ N₁ N₂ L₁ L₂ f hR1 hR2 hR3 hR4

/-- `Cslib.AbadiLamport.mem_specificationProperty_iff` characterizes membership in
`Cslib.AbadiLamport.specificationProperty`: a run is a machine
behavior and belongs to the supplementary property. This characterization is available to
importing modules without exposing the definition's body. -/
public theorem mem_specificationProperty_iff {E I : Type*} (states : Set (E × I))
    (F : Set states) (N : states → states → Prop) (L : Set (ℕ → states))
    (σ : ℕ → states) :
    σ ∈ specificationProperty states F N L ↔
      (σ 0 ∈ F ∧ ∀ i, N (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i) ∧ σ ∈ L := by
  rfl

/-- `Cslib.AbadiLamport.mem_visibleProperty_iff` characterizes membership in
`Cslib.AbadiLamport.visibleProperty`, witnessed by a specification run
with a stutter-equivalent visible projection. This characterization is available to importing
modules without exposing the definition's body. -/
public theorem mem_visibleProperty_iff {E I : Type*} (states : Set (E × I))
    (F : Set states) (N : states → states → Prop) (L : Set (ℕ → states)) (v : ℕ → E) :
    v ∈ visibleProperty states F N L ↔ ∃ σ ∈ specificationProperty states F N L,
      Cslib.LTL.Word.StutterEquiv Eq ⟨fun i => (σ i).val.1⟩ ⟨v⟩ := by
  rfl

end Cslib.AbadiLamport

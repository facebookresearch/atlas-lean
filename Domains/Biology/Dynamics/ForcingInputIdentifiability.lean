/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Finite.Basic

/-!
# Structural identifiability through the coefficient map

Conrad, Hyman and Eisenberg study when a parameter of an ODE model can be recovered from the
model's outputs. Eliminating the states gives monic input–output relations whose coefficients
form the *coefficient map* of the model, and the paper's argument turns on a property of that map
alone: whether parameters sharing a value of the map must agree in a given coordinate.

This module states that property for an abstract coefficient map and proves the abstract step the
paper's proof of its Theorem 1 uses: if one map *refines* another, in the sense that its fibres
are contained in the other's, then identifiability of a coordinate transfers from the coarser map
to the finer one. The paper's Lemma 2 says the coefficient map of a model with one parameter
scaled by a forcing input refines the original's, and Theorem 1 is the consequence.

Each notion comes in a plain form and a generic form carrying an exceptional set, since the
paper's Definition 1 asks only that identifiability hold for almost every parameter.

## What this module does not state

The paper's Theorem 1, its Corollaries 1 and 2, and its Lemmas 1 and 2 are all about how
substituting a forcing input acts on the input–output precursor under Ritt pseudo-division and
the characteristic set algorithm. Stating them faithfully needs differential polynomial rings,
rankings and pseudo-division, none of which is available here, so none of them is stated. The
paper's cholera example (its Section 8.2) is an application of Theorem 1 rather than part of it,
and is not stated either.

`LocallyIdentifiableValue` below is the finite-fibre form that the paper's proof of Theorem 1
uses, which is strictly stronger than its Definition 2: a constant coefficient map on `ℤ` with
`v θ = θ` satisfies Definition 2's neighbourhood form in the discrete setting while its fibre
carries infinitely many values.

Source: J. R. Conrad, J. M. Hyman and M. C. Eisenberg, *Examining the impact of forcing function
inputs on structural identifiability*, Mathematical Biosciences 402 (2026), 109814,
doi:[10.1016/j.mbs.2026.109814](https://doi.org/10.1016/j.mbs.2026.109814); read in
[arXiv:2407.02771v2](https://arxiv.org/abs/2407.02771v2) (20 Mar 2026), whose numbering is used;
the published text was not checked. Definitions 1 and 2, Lemma 2 and Theorem 1.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ForcingInputIdentifiability

variable {Θ C V : Type*} {ι : Type*}

/-- **A refinement of a coefficient map.** The map `c'` refines `c` when parameters it cannot
tell apart were already indistinguishable for `c`: every fibre of `c'` lies in a fibre of `c`.
This is the conclusion of the paper's Lemma 2 for a model with a parameter scaled by a forcing
input. -/
def Refines (c' c : Θ → C) : Prop :=
  ∀ θ θ' : Θ, c' θ = c' θ' → c θ = c θ'

/-- A coefficient map refines itself. -/
theorem refines_refl (c : Θ → C) : Refines c c := fun _ _ h => h

/-- Refinement is transitive. -/
theorem Refines.trans {c₁ c₂ c₃ : Θ → C} (h₁ : Refines c₁ c₂) (h₂ : Refines c₂ c₃) :
    Refines c₁ c₃ := fun θ θ' h => h₂ θ θ' (h₁ θ θ' h)

/-- **Globally identifiable value.** The value `v θ k` of the coordinate `k` is determined by the
coefficient map. This is the coefficient-map form of the paper's Definition 1 without its
genericity; `GloballyIdentifiableValueOutside` carries that. -/
def GloballyIdentifiableValue (c : Θ → C) (v : Θ → ι → V) (k : ι) : Prop :=
  ∀ θ θ' : Θ, c θ = c θ' → v θ k = v θ' k

/-- **Globally identifiable value away from an exceptional set.** The paper's Definition 1 asks
for identifiability at almost every parameter; here the parameters it may fail at are collected
in `E`. -/
def GloballyIdentifiableValueOutside (c : Θ → C) (v : Θ → ι → V) (E : Set Θ) (k : ι) : Prop :=
  ∀ θ ∉ E, ∀ θ' ∉ E, c θ = c θ' → v θ k = v θ' k

/-- **Locally identifiable value.** Each fibre of the coefficient map carries only finitely many
values of the coordinate `k`. This is the finite-fibre form that the paper's proof of Theorem 1
uses, and it is stronger than its Definition 2, which asks only that the value be determined near
a given parameter. -/
def LocallyIdentifiableValue (c : Θ → C) (v : Θ → ι → V) (k : ι) : Prop :=
  ∀ θ : Θ, {w : V | ∃ θ', c θ' = c θ ∧ v θ' k = w}.Finite

/-- **Locally identifiable value away from an exceptional set.** -/
def LocallyIdentifiableValueOutside (c : Θ → C) (v : Θ → ι → V) (E : Set Θ) (k : ι) : Prop :=
  ∀ θ ∉ E, {w : V | ∃ θ' ∉ E, c θ' = c θ ∧ v θ' k = w}.Finite

/-- **Refining preserves global identifiability of a value.** -/
theorem GloballyIdentifiableValue.of_refines {c c' : Θ → C} {v : Θ → ι → V} {k : ι}
    (h : Refines c' c) (hid : GloballyIdentifiableValue c v k) :
    GloballyIdentifiableValue c' v k :=
  fun θ θ' hθ => hid θ θ' (h θ θ' hθ)

/-- **Refining preserves global identifiability away from an exceptional set.** -/
theorem GloballyIdentifiableValueOutside.of_refines {c c' : Θ → C} {v : Θ → ι → V} {E : Set Θ}
    {k : ι} (h : Refines c' c) (hid : GloballyIdentifiableValueOutside c v E k) :
    GloballyIdentifiableValueOutside c' v E k :=
  fun θ hθ θ' hθ' hc => hid θ hθ θ' hθ' (h θ θ' hc)

/-- **Refining preserves local identifiability of a value.** Each fibre of the refined map lies
in a fibre of the original, so the values it carries form a subset of a finite set. -/
theorem LocallyIdentifiableValue.of_refines {c c' : Θ → C} {v : Θ → ι → V} {k : ι}
    (h : Refines c' c) (hid : LocallyIdentifiableValue c v k) :
    LocallyIdentifiableValue c' v k := by
  intro θ
  refine Set.Finite.subset (hid θ) ?_
  rintro w ⟨θ', hc, hv⟩
  exact ⟨θ', h θ' θ hc, hv⟩

/-- **Refining preserves local identifiability away from an exceptional set.** -/
theorem LocallyIdentifiableValueOutside.of_refines {c c' : Θ → C} {v : Θ → ι → V} {E : Set Θ}
    {k : ι} (h : Refines c' c) (hid : LocallyIdentifiableValueOutside c v E k) :
    LocallyIdentifiableValueOutside c' v E k := by
  intro θ hθ
  refine Set.Finite.subset (hid θ hθ) ?_
  rintro w ⟨θ', hθ', hc, hv⟩
  exact ⟨θ', hθ', h θ' θ hc, hv⟩

/-- **A model is identifiable when every coordinate is**, and refining preserves that. -/
theorem forall_globallyIdentifiableValue_of_refines {c c' : Θ → C} {v : Θ → ι → V}
    (h : Refines c' c) (hid : ∀ k, GloballyIdentifiableValue c v k) :
    ∀ k, GloballyIdentifiableValue c' v k :=
  fun k => (hid k).of_refines h

/-- **The same for local identifiability of every coordinate.** -/
theorem forall_locallyIdentifiableValue_of_refines {c c' : Θ → C} {v : Θ → ι → V}
    (h : Refines c' c) (hid : ∀ k, LocallyIdentifiableValue c v k) :
    ∀ k, LocallyIdentifiableValue c' v k :=
  fun k => (hid k).of_refines h

/-- **Global identifiability implies the finite-fibre form.** -/
theorem LocallyIdentifiableValue.of_globally {c : Θ → C} {v : Θ → ι → V} {k : ι}
    (hid : GloballyIdentifiableValue c v k) : LocallyIdentifiableValue c v k := by
  intro θ
  refine Set.Finite.subset (Set.finite_singleton (v θ k)) ?_
  rintro w ⟨θ', hc, hv⟩
  exact hv ▸ hid θ' θ hc

/-- **Global identifiability holds everywhere when it holds outside the empty set.** -/
theorem globallyIdentifiableValue_iff_outside_empty {c : Θ → C} {v : Θ → ι → V} {k : ι} :
    GloballyIdentifiableValueOutside c v ∅ k ↔ GloballyIdentifiableValue c v k :=
  ⟨fun h θ θ' hc => h θ (Set.notMem_empty θ) θ' (Set.notMem_empty θ') hc,
    fun h θ _ θ' _ hc => h θ θ' hc⟩

end Domains.Biology.Dynamics.ForcingInputIdentifiability

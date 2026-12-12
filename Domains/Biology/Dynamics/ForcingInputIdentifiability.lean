/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic

/-!
# Structural identifiability through the coefficient map

Conrad, Hyman and Eisenberg (2026) study when a parameter of an ODE model can be recovered from
the model's outputs. Eliminating the states gives monic input–output relations whose coefficients
form the *coefficient map* `c` of the model, and identifiability is a property of that map alone:
a parameter coordinate is globally identifiable when `c θ = c θ'` forces the two parameters to
agree in that coordinate, and locally identifiable when each fibre of `c` meets only finitely
many values of it, or only one value near a given parameter.

Their Theorem 1 says that scaling one parameter by a known non-constant forcing input preserves
both notions. Their Lemma 2 is the step that does the work: the parameter solution sets of the
scaled model are contained in those of the original, because a known time-varying input can only
add constraints. This module states identifiability for an abstract coefficient map and proves
the implication from Lemma 2 to Theorem 1: refining the coefficient map, in the sense that its
fibres shrink, preserves global identifiability, local identifiability at a point, and the
finite-fibre form of local identifiability.

What is not formalised here is the differential algebra behind Lemmas 1 and 2 — the action of the
substitution on the input–output precursor and the fibre containment it yields — and the source's
worked cholera example, which is an application rather than part of the theorem.

Source: J. R. Conrad, J. M. Hyman and M. C. Eisenberg, *Examining the impact of forcing function
inputs on structural identifiability*, Mathematical Biosciences 402 (2026), 109814,
doi:[10.1016/j.mbs.2026.109814](https://doi.org/10.1016/j.mbs.2026.109814); read in the preprint
[arXiv:2407.02771](https://arxiv.org/abs/2407.02771), whose numbering is used and whose text was
not checked against the published article. Definitions 1 and 2, Lemma 2 and Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Dynamics.ForcingInputIdentifiability

variable {Θ C : Type*} {ι : Type*}

/-- **Globally identifiable coordinate.** The coordinate `k` of the parameter is determined by
the coefficient map `c`: two parameters with the same coefficients agree at `k`. The source's
Definition 1, stated for the coefficient map as its Section 3 does. -/
def GloballyIdentifiableAt (c : Θ → C) (p : Θ → ι → Prop) (k : ι) : Prop :=
  ∀ θ θ' : Θ, c θ = c θ' → (p θ k ↔ p θ' k)

/-- **Globally identifiable value.** The value `v θ k` of the coordinate `k` is determined by the
coefficient map: two parameters with the same coefficients have the same value there. -/
def GloballyIdentifiableValue {V : Type*} (c : Θ → C) (v : Θ → ι → V) (k : ι) : Prop :=
  ∀ θ θ' : Θ, c θ = c θ' → v θ k = v θ' k

/-- **Locally identifiable value.** Only finitely many values of the coordinate `k` occur on any
one fibre of the coefficient map: the source's Definition 2, in the form that the fibre has
finitely many values of the parameter. -/
def LocallyIdentifiableValue {V : Type*} (c : Θ → C) (v : Θ → ι → V) (k : ι) : Prop :=
  ∀ θ : Θ, {w : V | ∃ θ', c θ' = c θ ∧ v θ' k = w}.Finite

/-- **A refinement of a coefficient map.** The map `c'` refines `c` when parameters it cannot
tell apart were already indistinguishable for `c`: every fibre of `c'` is contained in a fibre of
`c`. This is the conclusion of the source's Lemma 2 for the scaled model. -/
def Refines (c' c : Θ → C) : Prop :=
  ∀ θ θ' : Θ, c' θ = c' θ' → c θ = c θ'

/-- A coefficient map refines itself. -/
theorem refines_refl (c : Θ → C) : Refines c c := fun _ _ h => h

/-- Refinement is transitive. -/
theorem Refines.trans {c₁ c₂ c₃ : Θ → C} (h₁ : Refines c₁ c₂) (h₂ : Refines c₂ c₃) :
    Refines c₁ c₃ := fun θ θ' h => h₂ θ θ' (h₁ θ θ' h)

/-- **Refining preserves global identifiability of a coordinate.** This is how the source's
Theorem 1 follows from its Lemma 2: the scaled model's coefficient map refines the original's, so
every coordinate identifiable in the original is identifiable in the scaled model. -/
theorem GloballyIdentifiableAt.of_refines {c c' : Θ → C} {p : Θ → ι → Prop} {k : ι}
    (h : Refines c' c) (hid : GloballyIdentifiableAt c p k) :
    GloballyIdentifiableAt c' p k :=
  fun θ θ' hθ => hid θ θ' (h θ θ' hθ)

/-- **Refining preserves global identifiability of a value.** -/
theorem GloballyIdentifiableValue.of_refines {V : Type*} {c c' : Θ → C} {v : Θ → ι → V} {k : ι}
    (h : Refines c' c) (hid : GloballyIdentifiableValue c v k) :
    GloballyIdentifiableValue c' v k :=
  fun θ θ' hθ => hid θ θ' (h θ θ' hθ)

/-- **Refining preserves local identifiability of a value.** Each fibre of the refined map lies
in a fibre of the original, so the set of values it carries is a subset of a finite set. -/
theorem LocallyIdentifiableValue.of_refines {V : Type*} {c c' : Θ → C} {v : Θ → ι → V} {k : ι}
    (h : Refines c' c) (hid : LocallyIdentifiableValue c v k) :
    LocallyIdentifiableValue c' v k := by
  intro θ
  refine Set.Finite.subset (hid θ) ?_
  rintro w ⟨θ', hc, hv⟩
  exact ⟨θ', h θ' θ hc, hv⟩

/-- **A model is identifiable when every coordinate is.** Refining preserves that too. -/
theorem forall_globallyIdentifiableValue_of_refines {V : Type*} {c c' : Θ → C} {v : Θ → ι → V}
    (h : Refines c' c) (hid : ∀ k, GloballyIdentifiableValue c v k) :
    ∀ k, GloballyIdentifiableValue c' v k :=
  fun k => (hid k).of_refines h

/-- **The same for local identifiability of every coordinate.** -/
theorem forall_locallyIdentifiableValue_of_refines {V : Type*} {c c' : Θ → C} {v : Θ → ι → V}
    (h : Refines c' c) (hid : ∀ k, LocallyIdentifiableValue c v k) :
    ∀ k, LocallyIdentifiableValue c' v k :=
  fun k => (hid k).of_refines h

/-- **Global identifiability implies the local form.** If a coordinate's value is determined by
the coefficient map, each fibre carries exactly one value of it, so finitely many. -/
theorem LocallyIdentifiableValue.of_globally {V : Type*} {c : Θ → C} {v : Θ → ι → V} {k : ι}
    (hid : GloballyIdentifiableValue c v k) : LocallyIdentifiableValue c v k := by
  intro θ
  refine Set.Finite.subset (Set.finite_singleton (v θ k)) ?_
  rintro w ⟨θ', hc, hv⟩
  exact hv ▸ hid θ' θ hc

end Domains.Biology.Dynamics.ForcingInputIdentifiability

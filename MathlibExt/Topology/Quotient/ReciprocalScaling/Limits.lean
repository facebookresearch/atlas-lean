/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ReciprocalScaling.Reflection
import Mathlib.Tactic

/-!
# Neighborhoods and convergence at the exceptional orbits
-/

public noncomputable section
open Set Filter Function Topology
namespace Topology.ReciprocalScaling
open scoped Topology.ReciprocalScaling

lemma tip_filter : 𝓝 tip = comap product (𝓝 0) := by
  apply le_antisymm
  · have h := product_continuous.tendsto tip
    rw [tip_read] at h; exact h.le_comap
  · intro U h; obtain ⟨V,vu,op,z⟩ := mem_nhds_iff.mp h
    obtain ⟨a,b⟩ := zero_forces op z
    have v := (op.preimage continuous_horizontal).inter (op.preimage continuous_vertical)
    refine mem_comap.mpr ⟨(horizontal ⁻¹' V) ∩ (vertical ⁻¹' V),v.mem_nhds ⟨a,b⟩,?_⟩
    intro q hq; apply vu
    rcases labels_exhaust q with e|e|e
    exacts [e ▸ hq.1,e ▸ hq.2,e ▸ z]

private lemma chart_limit {A : Type*} {F : Filter A} {s : A → Orbit} {c : ℝ → Orbit}
    (ec : IsOpenEmbedding c) (hc : LeftInverse product c) (u : ℝ) :
    Tendsto s F (𝓝 (c u)) ↔ Tendsto (product ∘ s) F (𝓝 u) ∧ ∀ᶠ a in F, s a ∈ range c := by
  constructor
  · intro h; refine ⟨?_,h (ec.isOpen_range.mem_nhds (mem_range_self _))⟩
    simpa only [hc u] using (product_continuous.tendsto (c u)).comp h
  · rintro ⟨h,k⟩; apply ((ec.continuous.tendsto u).comp h).congr'
    filter_upwards [k] with a ha; obtain ⟨v,hv⟩ := ha
    change c (product (s a)) = s a; rw [← hv,hc]

/-- **An axis limit needs product convergence and eventual membership in its chart.**
A net of reciprocal orbit classes converges to the origin orbit exactly when its products tend
to zero. It converges to the horizontal (respectively vertical) axis label exactly when this
product limit holds and eventually its classes belong to the corresponding open chart.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
theorem limits {A : Type*} (F : Filter A) (s : A → Orbit) :
    (Tendsto s F (𝓝 tip) ↔ Tendsto (product ∘ s) F (𝓝 0)) ∧
    (Tendsto s F (𝓝 (horizontal 0)) ↔ Tendsto (product ∘ s) F (𝓝 0) ∧
      ∀ᶠ a in F, s a ∈ range horizontal) ∧
    (Tendsto s F (𝓝 (vertical 0)) ↔ Tendsto (product ∘ s) F (𝓝 0) ∧
      ∀ᶠ a in F, s a ∈ range vertical) := by
  exact ⟨by rw [tip_filter,tendsto_comap_iff],chart_limit horizontal_open horizontal_read _,
    chart_limit vertical_open vertical_read _⟩

end Topology.ReciprocalScaling

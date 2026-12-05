/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.Function
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Liouville's theorem for pole-free elliptic functions

An elliptic function for a period pair with nonnegative meromorphic order at
all points has a single constant that agrees with it on a punctured neighbourhood
of each point; it need not equal that constant at every point.
We apply Liouville's theorem to the analytic normal form rather than to the
possibly altered values at the centres of the punctured neighbourhoods.

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31 (2017), Chapter I, §3,
  p. 42, first paragraph of the proof of Corollary 3.2.
  https://www.jmilne.org/math/CourseNotes/MF.pdf
* `MathlibExt.Analysis.SpecialFunctions.Elliptic.AbelTheorem`, specifically
  `card_eq_and_sum_sub_sum_mem` and `eq_of_differentiable_of_isLatticePeriodic`,
  uses the same normal-form and compact-range arguments under different hypotheses.
-/

public section

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville

private theorem latticePeriodic_of_punctured_eq {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : L.IsLatticePeriodic f) (hg : Continuous g) (he : ∀ z, g =ᶠ[𝓝[≠] z] f) :
    L.IsLatticePeriodic g := by
  intro ω z
  let t : ℂ ≃ₜ ℂ := Homeomorph.addRight (ω : ℂ)
  have ht : Tendsto t (𝓝[≠] z) (𝓝[≠] (t z)) := (t.map_punctured_nhds_eq z).le
  have hc : ContinuousAt (g ∘ t) z := hg.continuousAt.comp t.continuous.continuousAt
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z)
    hc.continuousWithinAt hg.continuousAt.continuousWithinAt
  filter_upwards [(he (t z)).comp_tendsto ht, he z] with w h₁ h₂
  exact h₁.trans ((hf ω w).trans h₂.symm)

/-- **A pole-free elliptic function is constant in meromorphic normal form.** If $f$ is
elliptic for the period pair $L$ and has nonnegative meromorphic order at every point of
$\mathbb{C}$, there is a single $c \in \mathbb{C}$ such that $f$ agrees with $c$ on a punctured
neighbourhood of every point. This need not be pointwise equality for the unnormalized $f$.
The boundedness argument is from J. S. Milne, *Modular Functions and Modular Forms*, v1.31,
Chapter I, §3, proof of Corollary 3.2, p. 42. -/
theorem exists_eventuallyEq_const_of_nonneg_order (L : PeriodPair) (f : ℂ → ℂ)
    (hf : L.IsEllipticFunction f) (horder : ∀ z, 0 ≤ meromorphicOrderAt f z) :
    ∃ c : ℂ, ∀ z, f =ᶠ[𝓝[≠] z] fun _ ↦ c := by
  let g := toMeromorphicNFOn f univ
  have hm : MeromorphicOn f univ := hf.meromorphic.meromorphicOn
  have he (z : ℂ) : g =ᶠ[𝓝[≠] z] f := hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have ha (z : ℂ) : AnalyticAt ℂ g z := by
    have hnf : MeromorphicNFAt g z :=
      (meromorphicNFOn_toMeromorphicNFOn f univ) (mem_univ z)
    apply hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    simpa only [g, meromorphicOrderAt_toMeromorphicNFOn hm (mem_univ z)] using horder z
  have hd : Differentiable ℂ g := fun z ↦ (ha z).differentiableAt
  have hp := latticePeriodic_of_punctured_eq hf.periodic hd.continuous he
  have hcompact := IsZLattice.isCompact_range_of_periodic L.lattice g hd.continuous
    (fun z ω hω ↦ hp ⟨ω, hω⟩ z)
  obtain ⟨c, hc⟩ := hd.exists_const_forall_eq_of_bounded hcompact.isBounded
  exact ⟨c, fun z ↦ (he z).symm.trans (Eventually.of_forall hc)⟩

end MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville

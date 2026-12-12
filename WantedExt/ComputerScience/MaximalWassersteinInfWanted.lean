/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace ReturnDistribution

noncomputable def wassersteinInf (F G : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ (Ω : Type) (m : MeasurableSpace Ω),
    letI := m; ∃ (P : ProbabilityMeasure Ω) (U V : Ω → ℝ),
      Measurable U ∧ Measurable V ∧
        P.map U = F ∧ P.map V = G ∧
        essSup (fun ω ↦ (‖U ω - V ω‖₊ : ℝ≥0∞)) (P : Measure Ω) ≤ d}

-- The set of component distances over all state–action pairs is nonempty.
theorem image_univ_nonempty_wassersteinInf {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (Z₁ Z₂ : ReturnDistribution S A) :
    (Finset.univ.image
      (fun q : S × A ↦ wassersteinInf (Z₁ q.1 q.2) (Z₂ q.1 q.2))).Nonempty := by
  rw [Finset.image_nonempty, Finset.univ_nonempty_iff]
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨(s, a)⟩

/-- **Maximal ∞-Wasserstein distance.** Let $\mathcal{X}$ and $\mathcal{A}$ be finite nonempty sets
of states and actions. For return-distribution functions $Z_1$ and $Z_2$, the maximal
$\infty$-Wasserstein distance is
$\bar d_\infty(Z_1, Z_2) = \max_{(x, a) \in \mathcal{X} \times \mathcal{A}}
d_\infty(Z_1(x, a), Z_2(x, a)) \in [0, \infty]$, where, for Borel probability measures $F$ and $G$
on $\mathbb{R}$,
$d_\infty(F, G) = \inf_{(U, V)} \mathrm{ess\,sup}\, |U - V| \in [0, \infty]$, the infimum over all
pairs $(U, V)$ of real random variables on a common probability space with respective laws $F$
and $G$, the essential supremum taken with respect to that probability.

In Lean, `wassersteinInf F G` is that infimum, stated with `essSup` of `‖U - V‖₊` in
$[0, \infty]$ and the laws via `ProbabilityMeasure.map`; the maximum is `Finset.max'` over the
finite nonempty set of state–action pairs.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017),
PMLR 70, pp. 449–458, Sections 3.1–3.2 (p. 451); the same paper as arXiv:1707.06887v1,
Section 3.1 (p. 3), which writes the essential supremum in $\|U\|_\infty$ where the proceedings
print a supremum. -/
def_wanted maximalWassersteinInf {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] (Z₁ Z₂ : ReturnDistribution S A) :
    {d : ℝ≥0∞ // d = (Finset.univ.image
      (fun q : S × A ↦ wassersteinInf (Z₁ q.1 q.2) (Z₂ q.1 q.2))).max'
      (image_univ_nonempty_wassersteinInf Z₁ Z₂)}

end ReturnDistribution

end Cslib.Algorithms.Lean.MarkovDecision

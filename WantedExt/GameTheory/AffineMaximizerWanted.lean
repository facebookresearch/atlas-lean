/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.AffineMaximizer

namespace MetaMathlibExt

open MathlibExt.GameTheory.MechanismDesign
open AffineMaximizer

/-- **Affine maximizers and weighted Groves payments.** With finitely many agents, a rule
with values in a fixed subrange `S` is an affine maximizer exactly when some nonnegative
weights, at least one positive, and outcome offsets make its choice maximize the offset
plus weighted social welfare at every report profile. For a score-maximizing rule with
strictly positive weights and pivot terms independent of each agent's own report, the
weighted Groves payment subtracts the reciprocal-weight-scaled sum of the chosen outcome's
offset and the other agents' weighted reports from the pivot term.

The subtype codomain enforces membership in the fixed subrange; no finiteness assumption
on outcomes or existence of a maximizer for arbitrary scores is imposed.

Sources: N. Nisan, *Introduction to mechanism design (for computer scientists)*,
Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.5.3,
Definition 9.30 and Proposition 9.31; R. Lavi, *Computationally efficient approximation
mechanisms*, Chapter 12 of the same volume, Definition 12.23. -/
public theorem_wanted affineMaximizer_weightedGroves_spec
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (S : Set Ω) (f : (ι → Ω → ℝ) → S) :
    (IsAffineMaximizer f ↔
      ∃ (w : ι → ℝ) (c : S → ℝ), (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
        ∀ (b : ι → Ω → ℝ) (a : S),
          c a + VCG.welfare (weightedProfile w b) (a : Ω) ≤
            c (f b) + VCG.welfare (weightedProfile w b) (f b : Ω)) ∧
    (∀ (w : ι → ℝ) (c : S → ℝ) (h : ι → (ι → Ω → ℝ) → ℝ),
      MaximizesScore f w c → (∀ i, 0 < w i) → VCG.IndependentOfOwn h →
        ∀ (b : ι → Ω → ℝ) (i : ι),
          weightedGrovesPayment w c h f b i =
            h i b - (1 / w i) *
              (c (f b) + ∑ j ∈ Finset.univ.erase i, w j * b j (f b : Ω)))

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.LeftInvariantMean

/-!
# Left-invariant means on homomorphic images
-/

@[expose] public section

open BoundedContinuousFunction WithTopology MetaMathlibExt

namespace MathlibExt.GroupTheory.LeftInvariantMeanQuotientWanted

/-- A surjective homomorphic image of a group with a left-invariant mean admits a
left-invariant mean, given by applying the original mean to the pullback of each bounded
real function. Functions are taken on the discrete copies of the groups.

Source: Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
Proposition 2.1.16(2), p. 74,
https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf.
The source uses right translations; `LeftInvariantMean` uses left translations. -/
public theorem_wanted exists_leftInvariantMean_of_surjective
    {G : Type*} {Q : Type*} [Group G] [Group Q]
    (m : LeftInvariantMean G) (π : G →* Q) (hπ : Function.Surjective π) :
    ∃ M : LeftInvariantMean Q, ∀ f : WithDiscreteTopology Q →ᵇ ℝ,
      M.toPositiveLinearMap f = m.toPositiveLinearMap (f.compContinuous
        ⟨fun x ↦ toTopology _ (π (ofTopology x)), continuous_of_discreteTopology⟩)

end MathlibExt.GroupTheory.LeftInvariantMeanQuotientWanted

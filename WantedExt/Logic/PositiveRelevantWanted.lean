/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Logic.PositiveRelevant.Correspondence

/-!
# Completeness and strict separations for positive relevant logics

These are the canonical-model and separation results reported in S. B. Knudstorp,
*Undecidability in relevant logic*, [§2.2](https://arxiv.org/abs/2605.29880v2). The soundness
inclusions go in the opposite direction and do not imply these claims.
-/

public section

namespace MathlibExt.Logic.PositiveRelevant

/-- Every formula valid throughout the corresponding class of Routley–Meyer frames is
Hilbert-derivable. This is the completeness direction, not just correspondence on one frame. -/
public theorem_wanted complete (L : System) :
    classLogic.{0} (fun F => F.ForSystem L) ⊆ L.logic

/-- For B⁺, validity on *all* Routley–Meyer frames implies derivability from the basic
schemes and rules. No TWJ⁺ relational laws are assumed. -/
public theorem_wanted basic_complete :
    classLogic.{0} (fun _ => True) ⊆ {a | BasicDerives a}

/-- Necessity of the E right-normal condition in Proposition 2.7 for the two-scheme
positive presentation: in an E⁺-validating frame, each point lies in its product with N. -/
public theorem_wanted e_rightNormal {K : Type*} (F : Frame K)
    (h : ∀ a, Derives .e a → F.Valid a) : ∀ x, ∃ n ∈ F.normal, F.rel x n x

/-- The last three extensions in the positive hierarchy each separate theorem sets.
The non-strict inclusions are `system_inclusions`. -/
public theorem_wanted properExtensions : System.c.logic ⊂ System.t.logic ∧
    System.t.logic ⊂ System.e.logic ∧ System.e.logic ⊂ System.r.logic

end MathlibExt.Logic.PositiveRelevant

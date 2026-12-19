/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Presentation
public import MathlibExt.GroupTheory.BrinThompsonGroup

@[expose] public section

namespace WantedExt.Geometry.BrinThompsonFinitePresentationWanted

/-- **Finite presentations of the Brin–Thompson groups.** For every positive integer `n`,
the group `nV` is finitely presented and admits a presentation with `2 * n + 4` generators
and a finite set of `10 * n ^ 2 + 10 * n + 10` relators.

Source: J. Hennig and F. Matucci, *Presentations for the higher dimensional Thompson groups nV*,
Pacific Journal of Mathematics 257 (2012), §6.2, Theorem 25 of
<https://arxiv.org/pdf/1105.3714v1>. -/
public theorem_wanted brinThompsonFinitePresentation (n : ℕ) (hn : 0 < n) :
    Group.IsFinitelyPresented ↥(BrinThompson.group n) ∧
      ∃ P : Group.Presentation ↥(BrinThompson.group n) (Fin (2 * n + 4)),
        P.rel.Finite ∧ P.rel.ncard = 10 * n ^ 2 + 10 * n + 10

end WantedExt.Geometry.BrinThompsonFinitePresentationWanted

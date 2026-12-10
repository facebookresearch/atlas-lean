/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-13.12`), CC BY 4.0.
# Finite presentability of automorphism groups of hyperbolic groups

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 13.12 (O. V. Bogopolski).

Hyperbolic groups are word-hyperbolic groups (`Group.IsHyperbolic` from `MathlibExt`: some finite
generating family has a Gromov-hyperbolic word metric); finite presentability is Mathlib's
`Group.IsFinitelyPresented`.
-/
module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import MathlibExt.GroupTheory.HyperbolicGroup
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted

universe u

/-- Kourovka 13.12: the automorphism group of every hyperbolic group is finitely presented. -/
def conjecture : Prop :=
  ∀ (G : Type u) [Group G], Group.IsHyperbolic G → Group.IsFinitelyPresented (MulAut G)

-- Carried source audit `KOU-13.12` (see the Moved/ record).

/--
Resolved true: Yes (M. Carette, J. London Math. Soc. 84 (2011)). Added to the Notebook in v49;
stale since 2011. Kourovka Notebook v50 (2 Nov 2026), Problem 13.12 marked solved: see note;
entry status dated 2026-10-20 cites the v48 (6 Oct) revision. This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: The Kourovka
Notebook, 21st edition, arXiv:1401.0300v50 (2 November 2026),
https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka13Problem12`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted

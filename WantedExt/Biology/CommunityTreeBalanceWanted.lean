/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.Normalization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Balance at a community-tree split -/

@[expose] public section

namespace WantedExt.Biology.CommunityTreeBalanceWanted

open MathlibExt.Biology.Omics.Normalization

/-- The group geometric mean, used for a nonempty group of strictly positive parts. -/
noncomputable def geometricMean {ι : Type*} (U : Finset ι) (x : PosComposition ι) : ℝ :=
  (∏ i ∈ U, x.1 i) ^ (1 / (U.card : ℝ))

/-- The oriented coordinate comparing the left and right group geometric means. -/
noncomputable def balance {ι : Type*} (L R : Finset ι) (x : PosComposition ι) : ℝ :=
  Real.sqrt (((L.card : ℝ) * (R.card : ℝ)) / ((L.card : ℝ) + (R.card : ℝ))) *
    Real.log (geometricMean L x / geometricMean R x)

/-- At an internal node of a rooted binary tree on finitely many taxa, let `L` and `R`
be its disjoint, nonempty left and right descendant-leaf groups. The oriented balance is
`sqrt (r * s / (r + s)) * log (g_L / g_R)`, where `r = L.card`, `s = R.card`, and
`g_U` is the product of the parts in `U` raised to `1 / U.card`. The statement applies
to any such pair of groups, so no additional tree structure is needed. A common positive
rescaling leaves this coordinate unchanged, and exchanging the children negates it.

The coordinate compares geometric means, not group sums. `PosComposition` requires every
part to be strictly positive; no replacement policy for zero counts is prescribed.
Orthogonality of balance coordinates does not imply statistical independence.

Sources: J. J. Egozcue and V. Pawlowsky-Glahn, "Groups of Parts and Their Balances in
Compositional Data Analysis", Mathematical Geology 37 (2005), 795–828,
https://doi.org/10.1007/s11004-005-7381-9; J. T. Morton et al., "Balance Trees Reveal
Microbial Niche Differentiation", mSystems 2 (2017), e00162-16, Concept, equation (1),
https://doi.org/10.1128/mSystems.00162-16. -/
public theorem_wanted balance_spec {ι : Type*} [Fintype ι]
    (L R : Finset ι) (hL : L.Nonempty) (hR : R.Nonempty) (hdisjoint : Disjoint L R)
    (x : PosComposition ι) :
    balance L R x =
      Real.sqrt (((L.card : ℝ) * (R.card : ℝ)) / ((L.card : ℝ) + (R.card : ℝ))) *
        Real.log (geometricMean L x / geometricMean R x) ∧
    (∀ (t : ℝ) (ht : 0 < t), balance L R (x.smul t ht) = balance L R x) ∧
    balance R L x = -balance L R x

end WantedExt.Biology.CommunityTreeBalanceWanted

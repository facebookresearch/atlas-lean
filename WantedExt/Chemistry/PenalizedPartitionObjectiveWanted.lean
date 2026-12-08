/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Cheminformatics.PenalizedLogP
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Filter

namespace WantedExt.Chemistry

open Domains.Chemistry.Cheminformatics.PenalizedLogP

/-- **Penalized octanol–water partition-coefficient objective for molecules.**

For a molecule `m`, the penalized objective is
`J m = logP m - saScore m - ringPenalty (ringSizes m)`, where `logP m` estimates the
base-ten logarithm of the octanol–water partition coefficient, `saScore m ∈ [1, 10]` is the
synthetic accessibility score (larger values meaning harder synthesis), and
`ringPenalty (ringSizes m)` is the number of perceived rings of `m` with more than six atoms.

The three models are fixed parameters: `logP` and `saScore` are empirical cheminformatic
models computed from the molecular graph, and `ringSizes m` lists one size per perceived ring
of `m` under a fixed ring-perception convention (typically a smallest set of smallest rings);
that convention is part of the score. The ring term counts rings, not atoms: two
seven-membered rings contribute `2` and a single eight-membered ring contributes `1`
(`ringPenalty_two_sevens` and `ringPenalty_one_eight`). The three terms are reported on
different scales and summed without weights, so `J` is an objective of convention rather than
a physical quantity; it is dimensionless and is maximized. Values are comparable only within
one fixed implementation, which the fixed `logP`, `saScore` and `ringSizes` parameters
enforce, and the attainable range depends on the molecule set searched.

Source: A. Nigam, R. Pollice and A. Aspuru-Guzik, *Parallel tempered genetic algorithm guided
by deep neural networks for inverse molecular design*, Digital Discovery 1 (2022), 390–404,
Eq. 1 and the paragraph following it, which defines the ring penalty as the number of rings
larger than six, https://doi.org/10.1039/d2dd00003b, PMC9358752. -/
public def_wanted penalizedPartitionObjective (M : Type*)
    (logP saScore : M → ℝ) (ringSizes : M → Multiset ℕ)
    (hSA : ∀ m, saScore m ∈ Set.Icc 1 10) :
    { J : M → ℝ //
      ∀ m, J m = penalizedLogPFromRings (logP m) (saScore m) (ringSizes m) ∧
        J m = logP m - saScore m - (ringPenalty (ringSizes m) : ℝ) }

end WantedExt.Chemistry

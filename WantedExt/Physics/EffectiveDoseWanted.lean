/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

/-! # Effective dose in radiological protection -/

namespace WantedExt.Physics

/-- **Effective dose for a reference person.** Fix an exposure scenario and a sex-averaged
reference person of a given age. For each tissue `T` in the finite set `tissues`, let `H T`
be its equivalent dose in sieverts for that reference person and `w T` its prescribed
dimensionless tissue weight. The effective dose in sieverts is the real number
$E = \sum_{T \in \mathrm{tissues}} w_T H_T$.

The reference convention is already reflected in `H`; the sum runs over tissues, not people.
The formula takes the weights as supplied, without renormalising them. It returns one value
for protection comparisons, not a breakdown by organ or an assessment of an individual's risk.
Such an assessment calls for organ doses and information such as age at exposure.

Source: [ICRP, *Use of Dose Quantities in Radiological Protection*, Publication 147
(Executive Summary (a)–(c), (f)–(g); Key Points)][icrp2021dose]. -/
public def_wanted effectiveDose {ι : Type*} (tissues : Finset ι) (w H : ι → ℝ) :
    { E : ℝ // E = ∑ T ∈ tissues, w T * H T }

end WantedExt.Physics

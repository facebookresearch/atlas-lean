/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareDefs
public import MathlibExt.GameTheory.FairDivision.NashSocialWelfareApproximationRatio

/-!
# Maximum Nash social welfare with additive valuations is APX-hard

An instance gives finitely many agents a nonnegative integer value for each of finitely many
indivisible goods, and an allocation hands each good to one agent. The Nash social welfare of
an allocation is the geometric mean of the agents' values for the goods they receive, and the
problem is to maximize it.

There is a constant `c > 1` such that a polynomial-time algorithm returning, on every
instance, an allocation whose Nash social welfare times `c` is at least that of every
allocation would give `P = NP`.

Instances, their allocations and the agents' values are the repository's encoded problem
`MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare`, whose instances carry the
value matrix and whose allocations are maps from goods to agents; the objective is the
repository's `MathlibExt.GameTheory.FairDivision.Indivisible.nashSocialWelfare` at the
instance's values; and polynomial time and the classes `P` and `NP` are
`MetaMathlibExt.ComplexityTheory`'s, over the canonical bitstring encodings.

## References

* E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*, Information
  Processing Letters 122:17–20, 2017, https://doi.org/10.1016/j.ipl.2017.01.012; the sections
  cited below are those of https://arxiv.org/abs/1507.01159v1.
-/

@[expose] public section

namespace WantedExt.GameTheory.NashSocialWelfareApxHardnessWanted

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare
open MathlibExt.GameTheory.FairDivision.Indivisible

/-- **The values of an instance, as real numbers.** Agent `a` values good `r` at the entry of
the value matrix in row `a` and column `r`, which is `0` beyond the row's length.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, Section 1 of
https://arxiv.org/abs/1507.01159v1, where each agent has a nonnegative utility for each item;
the instances here take those values from an integer matrix. -/
def instanceValue (i : MaximumNashSocialWelfareInstance) :
    Fin i.2.1.length → Fin i.1 → ℝ :=
  fun a r => (i.2.1[a].getD r 0 : ℝ)

/-- **A polynomial-time approximation within a factor `c`.** The algorithm takes an instance
to a list naming, for each good, the agent that receives it; it runs in polynomial time in the
canonical encodings; and on every well-formed instance `c` times the Nash social welfare of
the allocation it names, at the instance's values, is at least the Nash social welfare of
every allocation. No condition involves the instance's bound `W`.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, Section 1 of
https://arxiv.org/abs/1507.01159v1, which asks for a polynomial-time algorithm approximating
that objective within a constant factor. -/
def IsPolyTimeApproximation (c : ℝ)
    (alg : MaximumNashSocialWelfareInstance → List ℕ) : Prop :=
  IsPolyTime alg ∧
    ∀ i : MaximumNashSocialWelfareInstance, (hi : WellFormed i) →
      haveI : Nonempty (Fin i.2.1.length) := ⟨⟨0, hi.1⟩⟩
      ∃ f : Fin i.1 → Fin i.2.1.length,
        (∀ r : Fin i.1, (alg i).getD r 0 = (f r : ℕ)) ∧
          ∀ g : Fin i.1 → Fin i.2.1.length,
            nashSocialWelfare (instanceValue i) g ≤ c * nashSocialWelfare (instanceValue i) f

/-- **Maximum Nash social welfare with additive valuations is APX-hard** (Lee 2017).

There is a constant `c > 1` such that a polynomial-time algorithm returning, on every
well-formed instance with its nonnegative integer values, an allocation whose Nash social
welfare times `c` is at least that of every allocation would give `P = NP`. Lee's reduction,
from vertex cover on 3-regular graphs, yields `c ≈ 1.00008`; the statement asks only that some
such constant exists, as the source's own theorem does.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, Section 2 of
https://arxiv.org/abs/1507.01159v1, which proves that there is a constant `μ > 1` such that
approximating the Nash social welfare within `μ` is NP-hard. The source's reduction uses
rational values; it does not state the integer-valued form. -/
public theorem_wanted maximumNashSocialWelfare_apxHard :
    ∃ c : ℝ, 1 < c ∧
      ((∃ alg : MaximumNashSocialWelfareInstance → List ℕ,
        IsPolyTimeApproximation c alg) → P = NP)

end WantedExt.GameTheory.NashSocialWelfareApxHardnessWanted

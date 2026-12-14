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

There is a constant `c > 1` such that a polynomial-time algorithm returning, on every instance,
an allocation whose Nash social welfare is within a factor `c` of the best would give `P = NP`.
The page's further sentence, that no polynomial-time approximation scheme exists unless
`P = NP`, follows by using such a scheme at that one `c`.

Instances, their allocations and the agents' values are the repository's encoded problem
`MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare`, whose instances carry the
value matrix and whose allocations are maps from goods to agents, and the objective is the
repository's `MathlibExt.GameTheory.FairDivision.Indivisible.nashSocialWelfare`, to which
`instanceNashSocialWelfare_eq_nashSocialWelfare` ties the form used here. Polynomial time and
the classes `P` and `NP` are `MetaMathlibExt.ComplexityTheory`'s, over the canonical bitstring
encodings.

## References

* E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*, Information
  Processing Letters 122:17–20, 2017, arXiv:1507.01159v1, Section 2,
  https://doi.org/10.1016/j.ipl.2017.01.012.
-/

@[expose] public section

namespace WantedExt.GameTheory.NashSocialWelfareApxHardnessWanted

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare
open MathlibExt.GameTheory.FairDivision.Indivisible

/-- **The values of an instance, as real numbers.** Agent `a` values good `r` at the entry of
the value matrix in row `a` and column `r`, which is `0` beyond the row's length.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, arXiv:1507.01159v1, Section 1, where each
agent has a nonnegative utility for each item, https://doi.org/10.1016/j.ipl.2017.01.012. -/
def instanceValue (i : MaximumNashSocialWelfareInstance) :
    Fin i.2.1.length → Fin i.1 → ℝ :=
  fun a r => (i.2.1[a].getD r 0 : ℝ)

/-- **The Nash social welfare of an allocation of an instance.** The geometric mean of the
agents' utilities: the product of the utilities, raised to the power one over the number of
agents.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, arXiv:1507.01159v1, Section 1, the objective
`(∏ u_i)^(1/n)`, https://doi.org/10.1016/j.ipl.2017.01.012. -/
noncomputable def instanceNashSocialWelfare (i : MaximumNashSocialWelfareInstance)
    (f : Fin i.1 → Fin i.2.1.length) : ℝ :=
  (∏ a, (utility i f a : ℝ)) ^ ((1 : ℝ) / (i.2.1.length : ℝ))

/-- **The best Nash social welfare an instance admits.** The supremum over the allocations of
all the goods, which is a maximum, the allocations being finitely many.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, arXiv:1507.01159v1, Section 1, the problem of
computing an allocation maximizing that objective,
https://doi.org/10.1016/j.ipl.2017.01.012. -/
noncomputable def optimalNashSocialWelfare (i : MaximumNashSocialWelfareInstance) : ℝ :=
  ⨆ f : Fin i.1 → Fin i.2.1.length, instanceNashSocialWelfare i f

/-- The objective used here is the repository's Nash social welfare for additive valuations,
at the instance's own value matrix.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, arXiv:1507.01159v1, Section 1; that the two
forms agree is derived here, https://doi.org/10.1016/j.ipl.2017.01.012. -/
theorem instanceNashSocialWelfare_eq_nashSocialWelfare
    (i : MaximumNashSocialWelfareInstance) [Nonempty (Fin i.2.1.length)]
    (f : Fin i.1 → Fin i.2.1.length) :
    instanceNashSocialWelfare i f = nashSocialWelfare (instanceValue i) f := by
  unfold instanceNashSocialWelfare nashSocialWelfare nashWelfare value bundleValue bundle
    utility instanceValue
  push_cast
  simp

/-- **A polynomial-time approximation within a factor `c`.** The algorithm takes an instance
to a list naming, for each good, the agent that receives it; it runs in polynomial time in the
canonical encodings; and on every well-formed instance the allocation it names has Nash social
welfare at least the best divided by `c`.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, arXiv:1507.01159v1, Section 1, which asks for
a polynomial-time algorithm approximating that objective within a constant factor,
https://doi.org/10.1016/j.ipl.2017.01.012. -/
def IsPolyTimeApproximation (c : ℝ)
    (alg : MaximumNashSocialWelfareInstance → List ℕ) : Prop :=
  IsPolyTime alg ∧
    ∀ i : MaximumNashSocialWelfareInstance, WellFormed i →
      ∃ f : Fin i.1 → Fin i.2.1.length,
        (∀ r : Fin i.1, (alg i).getD r 0 = (f r : ℕ)) ∧
          optimalNashSocialWelfare i ≤ c * instanceNashSocialWelfare i f

/-- **Maximum Nash social welfare with additive valuations is APX-hard** (Lee 2017).

There is a constant `c > 1` such that a polynomial-time algorithm returning on every
well-formed instance an allocation whose Nash social welfare is at least the best divided by
`c` would give `P = NP`. Lee's reduction, from vertex cover on 3-regular graphs, yields
`c ≈ 1.00008`; the statement asks only that some such constant exists, as the source's own
theorem does.

That the problem admits no polynomial-time approximation scheme unless `P = NP` follows: a
scheme supplies an algorithm at this `c`.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122:17–20, 2017, arXiv:1507.01159v1, Section 2, which proves
that there is a constant `μ > 1` such that approximating the Nash social welfare within `μ` is
NP-hard, https://doi.org/10.1016/j.ipl.2017.01.012. -/
public theorem_wanted maximumNashSocialWelfare_apxHard :
    ∃ c : ℝ, 1 < c ∧
      ((∃ alg : MaximumNashSocialWelfareInstance → List ℕ,
        IsPolyTimeApproximation c alg) → P = NP)

end WantedExt.GameTheory.NashSocialWelfareApxHardnessWanted

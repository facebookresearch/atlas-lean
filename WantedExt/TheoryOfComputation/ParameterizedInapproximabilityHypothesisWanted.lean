/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Complexity.KeyTheorems.ParameterizedWanted
public import WantedExt.Complexity.KeyTheorems.DinurGapAmplificationWanted
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ParameterizedInapproximabilityHypothesis

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.Parameterized
open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

/-- **Binary CSPs for PIH.** A well-formed finite CSP has a nonempty alphabet and a
nonempty list of constraints, each on two distinct variables. Constraint-list entries
are counted with multiplicity, so parallel constraints are allowed. Nonemptiness makes
the source's assignment maximum and satisfied-constraint fraction well-defined. -/
def IsPIHInstance (I : CSPInstance) : Prop :=
  CSPWellFormed I ∧ 0 < I.2.1 ∧ I.2.2 ≠ [] ∧
    ∀ c ∈ I.2.2, c.1 ≠ c.2.1

/-- **PIH input encoding.** Encode the existing CSP representation together with
`(|V| + |E|) * |Σ|` unary padding bits. Repeated allowed label pairs are removed,
preserving each validity function and all constraint multiplicities. On valid inputs,
each relation then has at most `|Σ|²` entries, so the encoded length is bounded above
by a polynomial in the source's size and below by that size. Thus the existing
encoded-length `FPT` notion uses the source's size convention. -/
def pihEncode (I : CSPInstance) : List Bool :=
  let J : CSPInstance :=
    (I.1, I.2.1, I.2.2.map fun c => (c.1, c.2.1, c.2.2.eraseDups))
  bitEncode (J, List.replicate ((I.1 + I.2.2.length) * I.2.1) true)

/-- **Parameterized Inapproximability Hypothesis (PIH).** There is an absolute real
constant `0 < ε < 1` such that no fixed-parameter tractable algorithm distinguishes
satisfiable binary CSPs from those of optimum strictly below `1 - ε`, parameterized
by the number of variables. The alphabet is finite and nonempty but is not fixed.
Constraints have distinct endpoints; parallel constraints are allowed.

For the finite, nonempty assignment space, optimum `1` means some assignment has
`cspVal = 1`, and optimum `< 1 - ε` means every assignment has value `< 1 - ε`.
The nonempty constraint list is the implicit condition of the source's fraction.
Every total parameterized problem agreeing on these promised cases is excluded from
the prerequisite `FPT` class, whose parameter padding must be computable. Answers
outside the promise are unrestricted. Inputs use `pihEncode` and parameter `I.1`.

Source: V. Guruswami, B. Lin, X. Ren, Y. Sun and K. Wu, "Parameterized
Inapproximability Hypothesis under Exponential Time Hypothesis", STOC 2024,
pp. 24–35, https://doi.org/10.1145/3618260.3649771. Hypotheses 1.1 and 2.1
and Section 2.1 of the ECCC TR23-188 edition, titled "Parameterized
Inapproximability Hypothesis under ETH". -/
public theorem_wanted parameterized_inapproximability_hypothesis :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ P : ParamProblem,
        (∀ I : CSPInstance, IsPIHInstance I →
          ((∃ σ : Fin I.1 → Fin I.2.1, cspVal I σ = 1) →
            P (pihEncode I) I.1 = true) ∧
          ((∀ σ : Fin I.1 → Fin I.2.1, (cspVal I σ : ℝ) < 1 - ε) →
            P (pihEncode I) I.1 = false)) →
        ¬ FPT P

end MetaMathlibExt.Complexity.KeyTheorems.ParameterizedInapproximabilityHypothesis

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ŁUKASIEWICZ LOGIC SATISFIABILITY is NP-complete

Source:
D. Mundici, "Satisfiability in many-valued sentential logic is NP-complete", Theoretical
Computer Science 52 (1987), 145-153, doi:10.1016/0304-3975(87)90083-1;
Z. Haniková and F. Jankovec, "Satisfiability in Łukasiewicz logic and its unbounded relative",
CSL 2026, LIPIcs 363 (2026), 14:1-14:18, doi:10.4230/LIPIcs.CSL.2026.14, Section 2.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LukasiewiczSatisfiabilityDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LukasiewiczSatisfiability

/-!
# ŁUKASIEWICZ LOGIC SATISFIABILITY is NP-complete

INSTANCE: a formula (term) `φ` of infinite-valued Łukasiewicz propositional logic over
variables `x₀, x₁, …`, built with the connectives `⊕`, `⊗`, `¬`, `→`, `∧`, `∨` and the
constants `0`, `1`. QUESTION: is `φ` satisfiable in the standard MV-algebra `[0, 1]Ł`, that is,
is there an assignment of real numbers in `[0, 1]` to the variables under which `φ` takes the
value `1`?

Mundici proves that satisfiability is NP-complete for the infinite-valued calculus of
Łukasiewicz (his abstract: "Cook's NP-completeness theorem is extended to all many-valued
sentential logics, including the infinite-valued calculus of Łukasiewicz"). The language and
semantics follow Haniková and Jankovec (Section 2), who use Mundici's result "on the
NP-completeness of the term satisfiability problem in `[0, 1]Ł`": the language of MV-algebras is
`⟨⊕, ⊗, ¬, →, 0, 1, ∧, ∨⟩`; in `[0, 1]Ł`, `¬a = 1 - a` and `a ⊗ b = max(0, a + b - 1)`, and
`a ⊕ b = ¬(¬a ⊗ ¬b)`, `a → b = ¬a ⊕ b`, `a ∧ b = a ⊗ (a → b)`, `a ∨ b = (a → b) → b`; the
designated value is `1`, and a term is satisfiable when some assignment gives it the value `1`.
On `[0, 1]` these definitions are `a ⊕ b = min(1, a + b)`, `a → b = min(1, 1 - a + b)`,
`a ∧ b = min(a, b)` and `a ∨ b = max(a, b)`, the closed forms `eval` uses.

The formula is written in postfix (reverse Polish) notation as a list of tokens: `0` is `¬`
(unary); `1`, `2`, `3`, `4`, `5` are `⊕`, `⊗`, `→`, `∧`, `∨` (binary, applied to the two most
recent subformulas in their written order); `6` and `7` are the constants `0` and `1`; and
`k + 8` is the variable `xₖ`. `parse` reads the tokens with a stack into `MVTerm`; a token list
is a formula exactly when `parse` returns one.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **ŁUKASIEWICZ LOGIC SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted lukasiewiczSatisfiability_mem_NP :
    lukasiewiczSatisfiabilityDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to ŁUKASIEWICZ LOGIC SATISFIABILITY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Mundici (1987); language and semantics as in Haniková and
Jankovec (2026), Section 2. -/
public theorem_wanted satDec_polyManyOneRed_lukasiewiczSatisfiability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lukasiewiczSatisfiabilityDec

end MetaMathlibExt.Complexity.NPComplete.LukasiewiczSatisfiability

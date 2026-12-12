/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Immerman.Inst

/-!
# Immerman-Szelepcsenyi theorem: NL = coNL

Nondeterministic logarithmic space is closed under complementation: `NL = coNL`, where `coNL`
is the class of complements of `NL` languages. A log-space nondeterministic register program
(`CSLibExt/Computability/Complexity/RegProgNL/`) counts, layer by layer, the window
configurations of a log-space machine for $L$ that are reachable from the initial one
(`CSLibExt/Computability/Complexity/Immerman/`), and with the exact count certifies that none of
them accepts; this puts the complement of every NL language in NL
(`Cslib.Complexity.Immerman.compl_mem_NL`).

## Main results

- `MetaMathlibExt.Complexity.KeyTheorems.Immerman.immerman_szelepcsenyi`:
  `NL = {L | Lᶜ ∈ NL}`.

## References

- N. Immerman, "Nondeterministic space is closed under complementation", SIAM Journal on
  Computing 17 (1988), 935-938.
- R. Szelepcsenyi, "The method of forced enumeration for nondeterministic automata", Acta
  Informatica 26 (1988), 279-284.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Immerman

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Immerman-Szelepcsenyi theorem: NL = coNL.** The complexity class NL is closed under
complementation: a decision problem $L$ belongs to NL if and only if its complement, the decision
problem that is true exactly on the bitstrings where $L$ is false, belongs to NL.

Source: N. Immerman, "Nondeterministic space
is closed under complementation", SIAM Journal on Computing 17 (1988), 935-938; R.
Szelepcsenyi, "The method of forced enumeration for nondeterministic automata", Acta
Informatica 26 (1988), 279-284. -/
public theorem immerman_szelepcsenyi :
    NL = {L : MetaMathlibExt.ComplexityTheory.DecisionProblem | Lᶜ ∈ NL} := by
  ext L
  constructor
  · exact Cslib.Complexity.Immerman.compl_mem_NL
  · intro h
    have := Cslib.Complexity.Immerman.compl_mem_NL (L := Lᶜ) h
    rwa [compl_compl] at this

end MetaMathlibExt.Complexity.KeyTheorems.Immerman

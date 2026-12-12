/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TQBF is PSPACE-complete

Source:
L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time", Proceedings of
the Fifth Annual ACM Symposium on Theory of Computing (STOC 1973), 1-9; C. H. Papadimitriou,
Computational Complexity, 1994, Theorem 7.4.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import CSLibExt.Complexity.KeyTheorems.TQBFDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# TQBF is PSPACE-complete

True quantified Boolean formulas are `PSPACE`-complete: `tqbfDec` is in `PSPACE` and every
`PSPACE` language polynomial-time many-one reduces to it. The instance decodes to a quantifier
prefix (existential `true` / universal `false` paired with a variable index) and a CNF formula;
well-formedness requires the prefix to quantify each variable `0, …, m - 1` exactly once and
every formula variable to be quantified.
-/


/-- **TQBF is PSPACE-complete.** The TQBF decision problem, of true quantified Boolean formulas
with a CNF matrix, lies in the class PSPACE of decision problems, and every decision problem in
PSPACE has a polynomial-time many-one reduction to it.

Source: L. J. Stockmeyer and A. R. Meyer, "Word problems
requiring exponential time", Proceedings of the Fifth Annual ACM Symposium on Theory of
Computing (STOC 1973), 1-9; C. H. Papadimitriou, Computational Complexity, 1994, Theorem
7.4. -/
public theorem_wanted tqbf_pspace_complete :
    tqbfDec ∈ PSPACE ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L tqbfDec

end MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

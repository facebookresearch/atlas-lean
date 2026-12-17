/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.TQBFDefs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE
import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTime
import CSLibExt.Complexity.TQBF.PSPACEHard

/-!
# TQBF is PSPACE-complete

`tqbfDec` lies in `PSPACE` and every problem in `PSPACE` reduces to it in polynomial time.

* Hardness is `Cslib.Complexity.TQBF.polyManyOneRed_tqbfDec`: a decider in space $n^d$ is turned
  into a quantified CNF formula expressing reachability of its accepting configuration
  (Stockmeyer and Meyer).
* Membership follows from Shamir's interactive proof for TQBF
  (`Cslib.Complexity.TQBFProtocol.tqbfDec_mem_IP`) and `IP ⊆ PSPACE`
  (`Cslib.Complexity.InteractiveProofs.ip_subset_pspace`).

## References

* L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time", Proceedings of
  the Fifth Annual ACM Symposium on Theory of Computing (STOC 1973), 1-9.
* C. H. Papadimitriou, Computational Complexity, 1994.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

open Cslib.Complexity.Classes

/-- **TQBF is PSPACE-complete.** The TQBF decision problem, of true quantified Boolean formulas
with a CNF matrix, lies in the class PSPACE of decision problems, and every decision problem in
PSPACE has a polynomial-time many-one reduction to it.

Source: L. J. Stockmeyer and A. R. Meyer, "Word problems
requiring exponential time", Proceedings of the Fifth Annual ACM Symposium on Theory of
Computing (STOC 1973), 1-9; C. H. Papadimitriou, Computational Complexity, 1994, Theorem
7.4. -/
public theorem tqbf_pspace_complete :
    tqbfDec ∈ PSPACE ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L tqbfDec :=
  ⟨Cslib.Complexity.InteractiveProofs.ip_subset_pspace Cslib.Complexity.TQBFProtocol.tqbfDec_mem_IP,
    Cslib.Complexity.TQBF.polyManyOneRed_tqbfDec⟩

end MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

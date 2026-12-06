/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.BinPacking

@[expose] public section

namespace Cslib.BinPackingNPCompleteWanted

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.BinPacking (binPackingDec)

/-- **BIN PACKING is NP-complete.** The bin packing decision problem belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979),
BIN PACKING; D. S. Johnson, "Fast algorithms for bin packing" (1974). -/
public theorem_wanted bin_packing_np_complete :
    binPackingDec ∈ NP ∧
      ∀ L : DecisionProblem, L ∈ NP → Cslib.Complexity.PolyManyOneRed L binPackingDec

end Cslib.BinPackingNPCompleteWanted

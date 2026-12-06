/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BinaryCspDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit

/-!
# SAT reduces to BINARY CONSTRAINT SATISFACTION

A polynomial-time many-one reduction from SAT to binary constraint satisfaction, obtained by
composing the existing SAT-to-3-COLOR and 3-COLOR-to-binary-constraint-satisfaction reductions.
The reduction preserves the decision on every bit string.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), CONSTRAINT SATISFACTION; R. Dechter, *Constraint Processing* (2003).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryCsp

/-- **SAT reduces to BINARY CONSTRAINT SATISFACTION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), CONSTRAINT SATISFACTION; R.
Dechter, *Constraint Processing* (2003). -/
public theorem satDec_polyManyOneRed_binaryCsp :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec binaryCspDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    Cslib.Complexity.Karp.satDec_polyManyOneRed_col3Dec
    Cslib.Complexity.Karp.col3Dec_polyManyOneRed_binaryCspDec

end MetaMathlibExt.Complexity.NPComplete.BinaryCsp

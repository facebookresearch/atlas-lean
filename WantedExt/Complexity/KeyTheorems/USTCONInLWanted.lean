/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Undirected ST-connectivity is in L (Reingold)

This module re-exports the decision problem `ustconDec` and the proved statement `ustcon_in_l`
from `CSLibExt.Complexity.KeyTheorems.USTCONInL`, along with its other imports
`Batteries.Util.ProofWanted`, `MathlibExt.Computability.Complexity`,
`MathlibExt.Computability.BinaryNatEncoding`, `CSLibExt.Computability.Complexity.Defs` and
`CSLibExt.Computability.Complexity.Classes`.

Source:
O. Reingold, "Undirected connectivity in log-space", Journal of the ACM 55 (2008), 1-24 (STOC
2005).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.USTCONInL

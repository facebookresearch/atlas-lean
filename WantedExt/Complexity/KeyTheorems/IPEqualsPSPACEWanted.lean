/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# IP = PSPACE (Shamir)

Source:
A. Shamir, "IP = PSPACE", Journal of the ACM 39 (1992), 869-877 (FOCS 1990); see also C. Lund,
L. Fortnow, H. Karloff, and N. Nisan, "Algebraic methods for interactive proof systems",
Journal of the ACM 39 (1992), 859-868.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.IPEqualsPSPACE

/-!
# IP = PSPACE (Shamir)

This module re-exports, from `CSLibExt.Complexity.KeyTheorems.IPEqualsPSPACE`, the proved
statement that the interactive-proof class `IP` of the shared file (polynomially many rounds,
polynomially many verifier coins, completeness at least `2/3`, soundness at most `1/3`) equals
`PSPACE`. It also re-exports its other imports: `Batteries.Util.ProofWanted`,
`MathlibExt.Computability.Complexity`, `MathlibExt.Computability.BinaryNatEncoding`,
`CSLibExt.Computability.Complexity.Defs`, and `CSLibExt.Computability.Complexity.Classes`.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NP is contained in PSPACE

Source:
S. Arora and B. Barak, Computational Complexity: A Modern Approach, Cambridge University Press,
2009, Theorem 4.14 (NP ⊆ PSPACE); C. H. Papadimitriou, Computational Complexity, Addison-
Wesley, 1994, Theorem 7.2.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.NPSubsetPSPACE

/-!
# NP is contained in PSPACE

This module re-exports, from `CSLibExt.Complexity.KeyTheorems.NPSubsetPSPACE`, the proved
statement that every language in the canonical `NP` class (polynomial-time verifiable) is in
`PSPACE` (polynomial-space decidable on the multi-tape model). It also re-exports its other
imports: `Batteries.Util.ProofWanted`, `MathlibExt.Computability.Complexity`,
`MathlibExt.Computability.BinaryNatEncoding`, `CSLibExt.Computability.Complexity.Defs`, and
`CSLibExt.Computability.Complexity.Classes`. The proof enumerates verifier witnesses in
polynomial space.
-/

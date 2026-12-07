/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# If P = NP then the polynomial hierarchy collapses to P

This module re-exports the proved statement `ph_collapses` from
`CSLibExt.Complexity.KeyTheorems.PHCollapse`, along with its other imports
`Batteries.Util.ProofWanted`, `CSLibExt.Computability.Complexity.Defs`, and
`CSLibExt.Computability.Complexity.Classes`.

Source:
S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009 (PH collapses to P if
P = NP); L. J. Stockmeyer, "The polynomial-time hierarchy", Theoretical Computer Science 3
(1976), 1-22.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.PHCollapse

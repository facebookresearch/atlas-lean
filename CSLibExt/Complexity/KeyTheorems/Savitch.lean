/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.SavitchTheorem.PSPACESubsetNPSPACE
public import CSLibExt.Computability.Complexity.SavitchTheorem.NPSPACESubsetPSPACE

/-!
# Savitch's theorem: NPSPACE = PSPACE

Nondeterministic polynomial space equals deterministic polynomial space. The shared `NPSPACE`
is the nondeterministic multi-tape polynomial-space class; `PSPACE` is the deterministic
multi-tape class. The inclusion `PSPACE ⊆ NPSPACE` views a deterministic machine as a
nondeterministic one (`Cslib.Complexity.Classes.PSPACE_subset_NPSPACE`); the inclusion
`NPSPACE ⊆ PSPACE` runs Savitch's midpoint recursion on the window configurations of a
space-bounded nondeterministic machine (`Cslib.Complexity.Savitch.NPSPACE_subset_PSPACE`).

## Main results

- `MetaMathlibExt.Complexity.KeyTheorems.Savitch.savitch`: `NPSPACE = PSPACE`.

## References

- W. J. Savitch, "Relationships between nondeterministic and deterministic tape complexities",
  Journal of Computer and System Sciences 4 (1970), 177-192.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Savitch

open Cslib.Complexity.Classes

/-- **Savitch's theorem: NPSPACE = PSPACE.** The complexity class NPSPACE of decision problems
decided in polynomial space by nondeterministic multi-tape Turing machines equals the class
PSPACE of decision problems decided in polynomial space by deterministic multi-tape Turing
machines.

Source: W. J. Savitch, "Relationships between
nondeterministic and deterministic tape complexities", Journal of Computer and System
Sciences 4 (1970), 177-192. -/
public theorem savitch :
    NPSPACE = PSPACE :=
  Set.Subset.antisymm Cslib.Complexity.Savitch.NPSPACE_subset_PSPACE PSPACE_subset_NPSPACE

end MetaMathlibExt.Complexity.KeyTheorems.Savitch

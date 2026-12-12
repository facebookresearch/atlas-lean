/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SeedPermutationOverlapSpectrum
public meta import MathlibExt.Complexity.SeedPermutationOverlapSpectrum

open SeedRelabel
#guard (pull ({true} : Finset Bool) (Equiv.swap false true)) == {false}
#guard (pull ({true} : Finset Bool) (Equiv.refl _)) == {true}
example : ¬∃ p : Equiv.Perm Bool, ((Finset.univ : Finset Bool) ∩ pull {true} p).card=0 := by
  rw [(spectrum Finset.univ {true} 0).1]; decide

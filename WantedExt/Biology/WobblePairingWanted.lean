/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CodonOmega
public import Mathlib.Data.Finset.Card
public import Domains.Biology.WobblePairing

/-! # Wobble pairing at the third codon position -/

@[expose] public section

namespace WantedExt.Biology.WobblePairingWanted

open MathlibExt.Biology.Phylogenetics.CodonModel

/-- Codon and anticodon are both indexed from 5′ to 3′ and pair antiparallel.
The anticodon third and second bases pair strictly with the codon first and second
bases, respectively: Watson–Crick partners have indices summing to three.
The anticodon first base pairs with the codon third base under Crick's table. -/
def ReadsCodon (first : Option (Fin 4)) (second third : Fin 4) (c : Codon) : Prop :=
  (c 0).val + third.val = 3 ∧ (c 1).val + second.val = 3 ∧ c 2 ∈ wobbleThirdBases first

end WantedExt.Biology.WobblePairingWanted

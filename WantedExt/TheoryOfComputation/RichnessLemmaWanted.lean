/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.CommunicationComplexity.Asymmetric
public import Mathlib.Data.Set.Card

@[expose] public section

namespace MathlibExt.TheoryOfComputation.RichnessLemmaWanted

open MathlibExt.Computability.CommunicationComplexity

def IsRich {X Y : Type*} (f : X → Y → Bool) (u v : ℕ) : Prop :=
  v ≤ {y : Y | u ≤ {x : X | f x y = true}.ncard}.ncard

/-- **Deterministic richness lemma.** Let `X` and `Y` be finite types and `u v a b` be
natural numbers with `0 < v`. If at least `v` columns of `f : X → Y → Bool` each
contain at least `u` entries equal to `true`, and a deterministic `[a, b]`-protocol
computes `f`, then `f` has a `1`-rectangle `A × B` with `|A| ≥ u / 2^a` and
`|B| ≥ v / 2^(a+b)`. The bounds are expressed without rounding as
`u ≤ |A| * 2^a` and `v ≤ |B| * 2^(a+b)`.

Source: Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson,
"On Data Structures and Asymmetric Communication Complexity", Journal of Computer
and System Sciences 57(1) (1998), 37–49; BRICS Report RS-94-41 (1994), Appendix,
"Proof of the Richness Lemma" (deterministic statement), and Lemma 5. -/
public theorem_wanted richness_lemma_wanted {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) (u v a b : ℕ) (hv : 0 < v) (hRich : IsRich f u v)
    (p : Protocol X Y) (hp : p.Computes f) (hab : p.IsABProtocol a b) :
    ∃ (A : Set X) (B : Set Y),
      IsOneRectangle f A B ∧ u ≤ A.ncard * 2 ^ a ∧ v ≤ B.ncard * 2 ^ (a + b)

end MathlibExt.TheoryOfComputation.RichnessLemmaWanted

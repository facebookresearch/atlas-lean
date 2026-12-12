/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

/-!
# Padding an alternating polynomial-hierarchy certificate

The ignored universal block implements the bounded-certificate form of the inclusion of an
existential level in the next universal level.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

/-- **Prepending an ignored universal certificate.** For a length bound $b$, a Boolean verifier
$R$, an input bitstring $x$ and a natural number $k$, the alternating statement with $k + 1$
blocks starting universally and verifier $(x,W) \mapsto R(x,\operatorname{tail}(W))$ is equivalent
to the statement with $k$ blocks starting existentially and verifier $R$. The tail of an empty
list is empty. Every block ranges over bitstrings of length at most $b(|x|)$, which includes the
empty bitstring even when $b(|x|) = 0$. At $k = 0$, the latter statement evaluates $R$ with an empty
certificate list.

Source: Markus Krötzsch, Stephan Mennicke and Lukas Gerlach, *Complexity Theory*, Lecture 17,
TU Dresden, 11 December 2023, Theorems 17.7 and 17.9, the certificate form of the inclusion. -/
public theorem_wanted altQuant_prepend_ignored_universal (b : ℕ → ℕ) (k : ℕ)
    (R : List Bool × List (List Bool) → Bool) (x : List Bool) :
    AltQuant b (k + 1) false (fun p => R (p.1, p.2.tail)) x ↔ AltQuant b k true R x

end Cslib.Complexity.Classes

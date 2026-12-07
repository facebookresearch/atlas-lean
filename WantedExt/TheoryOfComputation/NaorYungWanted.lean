/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Crypto.Framework.HashFunction

@[expose] public section

namespace Cslib.NaorYungWanted

open Cslib.Complexity.Classes Cslib.Crypto.Framework
open Cslib.Probability.PMF MetaMathlibExt.ComplexityTheory

local notation "Bits[" n "]" => (Fin n → Bool)

/-- Uniform probabilistic polynomial-time target-collision adversaries with a polynomial
fair-bit budget. Both stages use the same tape; the second can reconstruct the first stage's
state. The target algorithm receives the unary security parameter and its tape, and the
collision algorithm additionally receives the key. Polynomial time uses the repository's
canonical bitstring encodings. -/
def PPTTargetCollisionAdversary (keyLength q : Polynomial ℕ)
    (A : (n : ℕ) → TCRAdversary Bits[keyLength.eval n] (List Bool) Bits[q.eval n]) : Prop :=
  ∃ commit : List Bool × List Bool → List Bool,
    ∃ find : List Bool × List Bool × List Bool → List Bool,
      IsPolyTime commit ∧ IsPolyTime find ∧
        ∀ n, (A n).coins = uniformOfFintype Bits[q.eval n] ∧
          (∀ r, (A n).commit r = commit (List.replicate n true, List.ofFn r)) ∧
          (∀ k r, (A n).find k r =
            find (List.replicate n true, List.ofFn k, List.ofFn r))

/-- **Naor–Yung: one-way permutations yield universal one-way hash functions.**
For every one-way permutation family there is a keyed hash family on all finite bitstrings
with polynomial key and digest widths. Keys are uniform bitstrings: an efficient generator
on a unary security parameter and a fair random tape returns that tape as the key. One
uniform polynomial-time algorithm evaluates the hash on the unary parameter, key and message.
Digests have a fixed positive width at each parameter, so every message longer than that
width is compressed. Every uniform probabilistic polynomial-time adversary choosing its
target before receiving the independently sampled key has negligible probability of finding
a distinct message with the same digest. Quantification over polynomial tape budgets covers
both stages, including their shared state, via `PPTTargetCollisionAdversary`.

Sources: M. Naor and M. Yung, "Universal One-Way Hash Functions and their Cryptographic
Applications", Proceedings of the 21st Annual ACM Symposium on Theory of Computing, 1989;
O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge
University Press, 2004. -/
theorem_wanted naor_yung
    (f : (n : ℕ) → Bits[n] → Bits[n]) (hf : IsOneWayPermutation f) :
  ∃ (keyLength digestLength : Polynomial ℕ)
    (H : (n : ℕ) → HashFamily Bits[keyLength.eval n] (List Bool) Bits[digestLength.eval n])
    (genKey : List Bool × List Bool → List Bool)
    (evalH : List Bool × List Bool × List Bool → List Bool),
    IsPolyTime genKey ∧
    (∀ n (r : Bits[keyLength.eval n]),
      genKey (List.replicate n true, List.ofFn r) = List.ofFn r) ∧
    (∀ n, (H n).gen = uniformOfFintype Bits[keyLength.eval n]) ∧
    IsPolyTime evalH ∧
    (∀ n k x, evalH (List.replicate n true, List.ofFn k, x) =
      List.ofFn ((H n).hash k x)) ∧
    (∀ n, 0 < digestLength.eval n) ∧
    ∀ q : Polynomial ℕ,
      TargetCollisionResistant H (fun n => Bits[q.eval n])
        (PPTTargetCollisionAdversary keyLength q)

end Cslib.NaorYungWanted

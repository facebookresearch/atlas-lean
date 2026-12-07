/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction

/-!
# Second-preimage resistance

An unkeyed hash is evaluated at each security parameter on fixed-width bitstrings. The challenger
samples the target independently of the finder's random tape. The framework's collision game has
a trivial key, and the finder must return the target as its first output. If the hash family has a
single polynomial-time evaluator on the unary parameter and message, collision resistance against
a class admitting these finders implies second-preimage resistance with no probability loss or
compression assumption.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6 (2023),
  §8.11.1, Definition 8.6 (p. 336) and the first implication of (8.17) (p. 337).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open Cslib.Probability.PMF MetaMathlibExt.ComplexityTheory

local notation "Bits[" n "]" => (Fin n → Bool)

variable {out : ℕ → ℕ}

/-- **Second-preimage resistance** (Boneh and Shoup, §8.11.1, Definition 8.6, p. 336).
The unkeyed family `H` maps `n`-bit messages to `out n`-bit digests and has a single polynomial-time
evaluator on the unary parameter `1^n` and the message. For every polynomial coin bound `q`,
every finder given `1^n`, a uniform target `m`, and an independent uniform `q(n)`-bit tape must
have negligible probability of returning an `n`-bit `m' ≠ m` with `H n m' = H n m`. The finder's
second output is evaluated by a single polynomial-time function on those three bitstrings.
Lists encode bitstrings in increasing index order; evaluator outputs must have the stated widths
on these inputs. There is no key, target commitment, or compression assumption. At `n = 0` the
unique message has no distinct second preimage. -/
def SecondPreimageResistant (H : (n : ℕ) → Bits[n] → Bits[out n]) : Prop :=
  (∃ evalH : List Bool × List Bool → List Bool, IsPolyTime evalH ∧
    ∀ n m, evalH (List.replicate n true, List.ofFn m) = List.ofFn (H n m)) ∧
  ∀ q : Polynomial ℕ,
    CollisionResistant (K := fun _ => Unit) (fun n => ⟨PMF.pure (), fun _ => H n⟩)
      (fun n => Bits[n] × Bits[q.eval n]) fun A =>
        ∃ run : List Bool × List Bool × List Bool → List Bool, IsPolyTime run ∧
          ∀ n, (A n).coins = uniformOfFintype (Bits[n] × Bits[q.eval n]) ∧
            ∀ p, ((A n).find () p).1 = p.1 ∧
              List.ofFn ((A n).find () p).2 =
                  run (List.replicate n true, List.ofFn p.1, List.ofFn p.2)

end Cslib.Crypto.Framework

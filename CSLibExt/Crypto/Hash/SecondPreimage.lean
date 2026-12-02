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
samples the target, independently of the finder's random tape. In the framework's collision game,
the key is trivial and the finder must return the sampled target as its first output. Restricting
collision resistance to such finders proves the implication with no loss or compression assumption.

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

/-- **Collision resistance implies second-preimage resistance** (Boneh and Shoup, (8.17),
p. 337). For a polynomial-time unkeyed hash family, the implication holds when each collision
finder class `Adm q` admits the finders that sample a uniform target and a uniform `q(n)`-bit tape
independently, then return the target and their polynomial-time answer to it. -/
theorem SecondPreimageResistant.of_collisionResistant
    {H : (n : ℕ) → Bits[n] → Bits[out n]}
    (hH : ∃ evalH : List Bool × List Bool → List Bool, IsPolyTime evalH ∧
      ∀ n m, evalH (List.replicate n true, List.ofFn m) = List.ofFn (H n m))
    {Adm : (q : Polynomial ℕ) →
      ((n : ℕ) → CollisionFinder Unit Bits[n] (Bits[n] × Bits[q.eval n])) → Prop}
    (hclosed : ∀ q A (run : List Bool × List Bool × List Bool → List Bool), IsPolyTime run →
      (∀ n, (A n).coins = uniformOfFintype (Bits[n] × Bits[q.eval n]) ∧
        ∀ p, ((A n).find () p).1 = p.1 ∧
          List.ofFn ((A n).find () p).2 =
            run (List.replicate n true, List.ofFn p.1, List.ofFn p.2)) → Adm q A)
    (hcoll : ∀ q, CollisionResistant (K := fun _ => Unit)
      (fun n => ⟨PMF.pure (), fun _ => H n⟩) (fun n => Bits[n] × Bits[q.eval n]) (Adm q)) :
    SecondPreimageResistant H :=
  ⟨hH, fun q A ⟨run, hrun, hgame⟩ => hcoll q A (hclosed q A run hrun hgame)⟩

/-- **Second-preimage success is negligible for a polynomial-time finder.** A finder `A` that
agrees on all `n`-bit targets and `q(n)`-bit tapes with one polynomial-time evaluator `run` wins
with negligible probability, for a second-preimage-resistant family `H`. The winning event is
computed on a uniform pair of the target and the tape. -/
theorem SecondPreimageResistant.negligible {H : (n : ℕ) → Bits[n] → Bits[out n]}
    (h : SecondPreimageResistant H) (q : Polynomial ℕ)
    (A : (n : ℕ) → Bits[n] → Bits[q.eval n] → Bits[n])
    {run : List Bool × List Bool × List Bool → List Bool} (hrun : IsPolyTime run)
    (hA : ∀ n m r,
      List.ofFn (A n m r) = run (List.replicate n true, List.ofFn m, List.ofFn r)) :
    NegligibleAdv fun n => winProb ((uniformOfFintype (Bits[n] × Bits[q.eval n])).map fun p =>
      decide (p.1 ≠ A n p.1 p.2 ∧ H n p.1 = H n (A n p.1 p.2))) := by
  let B (n : ℕ) : CollisionFinder Unit Bits[n] (Bits[n] × Bits[q.eval n]) :=
    ⟨uniformOfFintype _, fun _ p => (p.1, A n p.1 p.2)⟩
  have hs := h.2 q B ⟨run, hrun, fun n => ⟨rfl, fun p => ⟨rfl, hA n p.1 p.2⟩⟩⟩
  refine hs.mono fun n => ?_
  exact (show _ = collAdvantage _ (B n) by
    rw [collAdvantage, collGame, PMF.pure_bind]
    rfl).le

end Cslib.Crypto.Framework

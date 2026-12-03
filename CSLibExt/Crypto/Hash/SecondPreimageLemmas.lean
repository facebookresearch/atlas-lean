/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.SecondPreimage

/-!
# Second-preimage experiments and reductions

A collision finder samples a uniform target and a uniform random tape, then returns the target
and its answer. The concrete collision advantage equals the success probability of the
second-preimage experiment. If the hash family has a single polynomial-time evaluator on the
unary parameter and message, collision resistance against a class admitting these finders gives
second-preimage resistance with no probability loss or compression assumption.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6 (2023),
  §8.11.1, Definition 8.6 (p. 336) and the first implication of (8.17) (p. 337).
-/

public section

namespace Cslib.Crypto.Framework

open Cslib.Probability.PMF MetaMathlibExt.ComplexityTheory

local notation "Bits[" n "]" => (Fin n → Bool)

variable {out : ℕ → ℕ}

/-- **Uniform-target collision advantage.** A collision finder that independently samples an
`n`-bit target and a `k`-bit tape, then returns the target and its answer `A`, has advantage
against the unit-key hash `H` equal to the probability of a distinct answer with the same digest
(Boneh and Shoup, Definition 8.6 and (8.17)). -/
theorem collAdvantage_uniformTarget_eq {n k d : ℕ} (H : Bits[n] → Bits[d])
    (A : Bits[n] → Bits[k] → Bits[n]) :
    collAdvantage (K := Unit) ⟨PMF.pure (), fun _ => H⟩
        ⟨uniformOfFintype (Bits[n] × Bits[k]), fun _ p => (p.1, A p.1 p.2)⟩ =
      winProb ((uniformOfFintype (Bits[n] × Bits[k])).map fun p =>
        decide (p.1 ≠ A p.1 p.2 ∧ H p.1 = H (A p.1 p.2))) := by
  rw [collAdvantage, collGame, PMF.pure_bind]
  rfl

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
  exact hs.mono fun n => (collAdvantage_uniformTarget_eq (H n) (A n)).ge

end Cslib.Crypto.Framework

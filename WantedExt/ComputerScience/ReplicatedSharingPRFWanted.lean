/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PPML.ReplicatedSharing
public import CSLibExt.Crypto.SymmetricKey.MultiKeyPRF

/-!
# Key setup and pseudorandomness for replicated zero sharing

This module states the remaining keyed-realization clauses of replicated three-party zero
sharing. A one-time setup samples three independent keys and starts a counter. Each invocation
uses `prfZeroSharing` at the current counter and advances it. For security, outputs are viewed in
the finite type of triples summing to zero. A distinguisher against this zero-sharing oracle is
simulated with three independently keyed function oracles; multi-key PRF security then makes the
real oracle indistinguishable from a uniformly random function into the zero-sharing type.

## Main definitions

* `PRFZeroSharingState`: the three keys and current counter.
* `prfZeroSharingSetup`: independent uniform keys with a fixed initial counter.
* `PRFZeroSharingState.keyView`: the two keys held by one party after setup.
* `prfZeroSharingStep`: one zero-sharing output followed by a counter update.
* `ZeroSharing`: triples whose entries sum to zero.
* `prfZeroSharingFunction`: the keyed zero-sharing oracle.
* `zeroSharingReduction`: simulation using three independently keyed function oracles.

## Main statement

* `prfZeroSharing_pseudorandom`: multi-key PRF security implies pseudorandomness of the
  zero-sharing oracle for every admissible class closed under the simulation.

## References

* [S. Wagh et al., *Falcon: Honest-Majority Maliciously Secure Framework for Private Deep
  Learning* (§3.2, p. 193; Figure 6, p. 207)][wagh2021falcon].
-/

@[expose] public section

namespace Cslib.Crypto.PPML.ReplicatedSharing

open Cslib.Crypto.Framework (OracleComp)
open Cslib.Crypto.PRF (PRFSecure multiKey)
open Cslib.Probability.PMF (uniformOfFintype)
open Finset

variable {K C R β : Type*}

/-- **State of the keyed zero-sharing generator.** The state consists of one key `keys i` chosen
by each of the three parties and a counter. After party `i` sends `keys i` to party `i + 1`, party
`i` holds `keys i` and `keys (i - 1)`, as recorded by `PRFZeroSharingState.keyView`.

Source: introduced here for the one-time setup of
[S. Wagh et al., *Falcon* (Figure 6, p. 207)][wagh2021falcon]. -/
structure PRFZeroSharingState (K C : Type*) where
  /-- The independently sampled key of each party. -/
  keys : Fin 3 → K
  /-- The current counter value. -/
  counter : C

/-- **The keys held by one party.** After the setup transmission, party `i` holds its own key
`keys i` and the key `keys (i - 1)` received from party `i - 1`.

Source: introduced here for the setup of
[S. Wagh et al., *Falcon* (Figure 6, p. 207)][wagh2021falcon]. -/
def PRFZeroSharingState.keyView (state : PRFZeroSharingState K C) (i : Fin 3) : K × K :=
  (state.keys i, state.keys (i - 1))

/-- **One-time setup for keyed zero sharing.** For a finite nonempty key type, sample the three
parties' keys independently and uniformly and pair them with the fixed initial counter. The
resulting holdings are given by `PRFZeroSharingState.keyView`.

Source: [S. Wagh et al., *Falcon* (Figure 6, p. 207)][wagh2021falcon]. -/
noncomputable def prfZeroSharingSetup [Fintype K] [Nonempty K] (initial : C) :
    PMF (PRFZeroSharingState K C) :=
  (uniformOfFintype (Fin 3 → K)).map fun keys => ⟨keys, initial⟩

/-- **One keyed zero-sharing invocation and counter update.** Apply the existing
`prfZeroSharing` construction to the three setup keys at the current counter, return its three
values, preserve the keys, and replace the counter by `next counter`. Taking `C = ℕ` and
`next = Nat.succ` is the source's `cnt++` operation.

Source: [S. Wagh et al., *Falcon* (§3.2, p. 193; Figure 6, p. 207)][wagh2021falcon]. -/
def prfZeroSharingStep [AddCommGroup R] (F : K → C → R) (next : C → C)
    (state : PRFZeroSharingState K C) : (Fin 3 → R) × PRFZeroSharingState K C :=
  (prfZeroSharing F state.keys state.counter, {state with counter := next state.counter})

/-- **The type of three-party zero sharings.** A zero sharing over an additive commutative group
is a triple whose entries sum to zero. -/
def ZeroSharing (R : Type*) [AddCommGroup R] :=
  {α : Fin 3 → R // ∑ i, α i = 0}

/-- Finite output groups give a finite type of zero sharings. -/
noncomputable instance [Fintype R] [DecidableEq R] [AddCommGroup R] : Fintype (ZeroSharing R) := by
  unfold ZeroSharing
  infer_instance

/-- The all-zero triple makes the zero-sharing type nonempty. -/
instance [AddCommGroup R] : Nonempty (ZeroSharing R) :=
  ⟨⟨0, by simp⟩⟩

/-- **The keyed zero-sharing oracle.** A vector of three keys and a counter value are sent to the
existing `prfZeroSharing` construction. Its sum-to-zero theorem packages the result as a
`ZeroSharing`.

Source's version: Wagh et al. use three pairwise-shared keys and a counter, with outputs modulo
`L = 2^ℓ`.

Source: [S. Wagh et al., *Falcon* (§3.2, p. 193; Figure 6, p. 207)][wagh2021falcon]. -/
def prfZeroSharingFunction [AddCommGroup R] (F : K → C → R) :
    (Fin 3 → K) → C → ZeroSharing R :=
  fun keys counter =>
    ⟨prfZeroSharing F keys counter, (prfZeroSharing_spec F).1 keys counter⟩

/-- **Simulating a zero-sharing oracle with three function oracles.** Replace each query `counter`
for a zero sharing by three queries `(0, counter)`, `(1, counter)`, `(2, counter)`. If their
answers are `v₀`, `v₁`, `v₂`, return the zero sharing whose entry `i` is `vᵢ - vᵢ₋₁`, then
continue the original adaptive computation. -/
def zeroSharingReduction [AddCommGroup R] :
    OracleComp C (ZeroSharing R) β → OracleComp (Fin 3 × C) R β
  | .pure b => .pure b
  | .liftBind counter k =>
      .liftBind (0, counter) fun v0 =>
        .liftBind (1, counter) fun v1 =>
          .liftBind (2, counter) fun v2 =>
            let values : Fin 3 → R := fun i => if i = 0 then v0 else if i = 1 then v1 else v2
            have hzero : ∑ i, (values i - values (i - 1)) = 0 := by
              rw [Fin.sum_univ_three]
              change (values 0 - values 2) + (values 1 - values 0) +
                (values 2 - values 1) = 0
              abel
            zeroSharingReduction (k ⟨fun i => values i - values (i - 1), hzero⟩)

/-- **Pseudorandomness of the keyed zero sharing.** At every security parameter, let `F` be a
keyed function with finite key, counter and output types. Three independent uniform keys form the
key of `prfZeroSharingFunction`; its random world is a uniformly random function from counters to
`ZeroSharing`, so every fresh counter receives an independent uniform zero sharing and repeated
counters receive the same one.

Let `AdmissibleZero` be the intended class of zero-sharing distinguishers and
`AdmissibleMulti` a class of distinguishers against three independently keyed copies of `F`.
Assume the zero-sharing class is closed under `zeroSharingReduction`, and assume those three
copies are jointly PRF-secure. Then the keyed zero-sharing oracle is PRF-secure relative to
`AdmissibleZero`. Ordinary PRF security supplies the joint hypothesis through
`Cslib.Crypto.PRF.multiKey_prf_of_prf` when its admissibility conditions hold.

Source's version: Wagh et al. use a PRF in §3.2 and "any seeded PNRG" in Figure 6 to generate the
correlated randomness. The source does not state or prove this reduction to multi-key PRF
security; that reduction is the wanted conclusion here.

Source: [S. Wagh et al., *Falcon* (§3.2, p. 193; Figure 6, p. 207)][wagh2021falcon]. -/
public theorem_wanted prfZeroSharing_pseudorandom
    {K C R S : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, AddCommGroup (R n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (F : (n : ℕ) → K n → C n → R n)
    (AdmissibleMulti : ((n : ℕ) → S n → OracleComp (Fin 3 × C n) (R n) Bool) → Prop)
    (AdmissibleZero : ((n : ℕ) → S n → OracleComp (C n) (ZeroSharing (R n)) Bool) → Prop)
    (_hReduction : ∀ D, AdmissibleZero D →
      AdmissibleMulti fun n s => zeroSharingReduction (D n s))
    (_hKeys : PRFSecure (fun n => multiKey (F n) 3) AdmissibleMulti) :
    PRFSecure (fun n => prfZeroSharingFunction (F n)) AdmissibleZero

end Cslib.Crypto.PPML.ReplicatedSharing

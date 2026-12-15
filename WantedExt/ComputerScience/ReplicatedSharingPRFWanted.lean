/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PPML.ReplicatedSharing
public import CSLibExt.Crypto.SymmetricKey.PRF

/-!
# Single-party security of replicated zero sharing

In the keyed realization of replicated zero sharing, party `i` knows the keys `kᵢ` and `kᵢ₋₁`.
The remaining key `kᵢ₊₁` is independent. This module gives the corrupt party its two keys and a
zero-sharing oracle. In the real game the oracle uses three keyed functions. In the hybrid game,
the function under the unknown key is replaced by a uniformly random function. Thus the corrupt
party's own entry is unchanged, while the other two entries are uniform subject to the sum being
zero. A reduction simulates either game with one query to the unknown-key oracle per zero-sharing
query.

## Main definitions

* `ZeroSharing`: triples whose entries sum to zero.
* `singlePartyZeroSharingAt`: a zero sharing from two known function values and one unknown value.
* `singlePartyZeroSharingReal`: the game with three independently uniform PRF keys.
* `singlePartyZeroSharingHybrid`: the game with the unknown-key function replaced by a random one.
* `singlePartyZeroSharingAdvantage`: the distinguishing advantage between those games.
* `singlePartyZeroSharingReduction`: their single-key PRF reduction.

## Main statement

* `prfZeroSharing_singleParty_pseudorandom`: single-key PRF security makes the two games
  indistinguishable for every admissible view family whose reduction is admissible.

## References

* [D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party
  Computation* (§7.1.2, p. 130)][evans2018pragmatic].
-/

@[expose] public section

namespace Cslib.Crypto.PPML.ReplicatedSharing

open Cslib.Crypto.Framework (AsymptoticallySecure OracleComp)
open Cslib.Crypto.PRF (PRFSecure)
open Cslib.Probability.PMF (uniformOfFintype)
open Finset

variable {K C R S β : Type*}

/-- **The type of three-party zero sharings.** A zero sharing over an additive commutative group
is a triple whose entries sum to zero. -/
def ZeroSharing (R : Type*) [AddCommGroup R] :=
  {α : Fin 3 → R // ∑ i, α i = 0}

/-- **A zero sharing from one unknown function value.** Fix a party `party` that knows the two keys
represented by `known = (k_party, k_(party-1))`. At a counter value, let `unknown` be the function
value under the remaining key `k_(party+1)`. Form the three keyed-function values in their cyclic
positions and return their successive differences. The entry held by `party` depends only on its
two known keys; the other two entries depend on `unknown` and are constrained to make the sum zero.
-/
def singlePartyZeroSharingAt [AddCommGroup R] (F : K → C → R) (party : Fin 3)
    (known : K × K) (unknown : R) (counter : C) : ZeroSharing R :=
  let values : Fin 3 → R := fun i =>
    if i = party then F known.1 counter else if i = party - 1 then F known.2 counter else unknown
  have hzero : ∑ i, (values i - values (i - 1)) = 0 := by
    rw [Fin.sum_univ_three]
    change (values 0 - values 2) + (values 1 - values 0) + (values 2 - values 1) = 0
    abel
  ⟨fun i => values i - values (i - 1), hzero⟩

/-- **Real view of one corrupt party.** Sample the three setup keys and the distinguisher's coins
independently and uniformly. Give party `party` its setup keys `(k_party, k_(party-1))` and answer
its oracle queries with `prfZeroSharing F keys`. The distinguisher is given the whole zero sharing,
which is at least as much information as the one entry the protocol gives the corrupt party.

Source's version: Evans, Kolesnikov and Rosulek state that this PRF-generated sharing is random
from the perspective of one corrupt party; they do not formalize the experiment.

Source: [D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party
Computation* (§7.1.2, p. 130)][evans2018pragmatic]. -/
noncomputable def singlePartyZeroSharingReal [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    [AddCommGroup R] (F : K → C → R) (party : Fin 3)
    (D : S → K × K → OracleComp C (ZeroSharing R) Bool) : PMF Bool :=
  (uniformOfFintype ((Fin 3 → K) × S)).map fun ω =>
    (D ω.2 (ω.1 party, ω.1 (party - 1))).run fun counter =>
      ⟨prfZeroSharing F ω.1 counter, (prfZeroSharing_spec F).1 ω.1 counter⟩

/-- **Hybrid view of one corrupt party.** Sample the two keys held by `party`, a uniformly random
function from counters to outputs for the remaining key, and the distinguisher's coins,
independently and uniformly. Keep the known-key function values as in the real game and use the
random function as the unknown value in `singlePartyZeroSharingAt`.

For each fresh counter, the corrupt party's own entry is exactly the one determined by its known
keys, while the other two entries are uniform subject to the sum being zero. A repeated counter
receives the same value from the sampled function. This is the explicit idealization of the
source's statement; the source does not define this game.

Source: [D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party
Computation* (§7.1.2, p. 130)][evans2018pragmatic]. -/
noncomputable def singlePartyZeroSharingHybrid [Fintype K] [Nonempty K] [Fintype C]
    [DecidableEq C] [Fintype R] [AddCommGroup R] [Fintype S] [Nonempty S]
    (F : K → C → R) (party : Fin 3)
    (D : S → K × K → OracleComp C (ZeroSharing R) Bool) : PMF Bool :=
  (uniformOfFintype ((K × K) × ((C → R) × S))).map fun ω =>
    (D ω.2.2 ω.1).run fun counter =>
      singlePartyZeroSharingAt F party ω.1 (ω.2.1 counter) counter

/-- **Single-party zero-sharing advantage.** The absolute difference between the probabilities
that a distinguisher outputs `true` in `singlePartyZeroSharingReal` and
`singlePartyZeroSharingHybrid`. -/
noncomputable def singlePartyZeroSharingAdvantage [Fintype K] [Nonempty K] [Fintype C]
    [DecidableEq C] [Fintype R] [AddCommGroup R] [Fintype S] [Nonempty S]
    (F : K → C → R) (party : Fin 3)
    (D : S → K × K → OracleComp C (ZeroSharing R) Bool) : ℝ :=
  |(singlePartyZeroSharingReal F party D true).toReal -
    (singlePartyZeroSharingHybrid F party D true).toReal|

/-- **Reduction from a corrupt party to the unknown-key oracle.** Given the two keys known to
`party`, translate each zero-sharing query into one query to the oracle representing the function
under the remaining key. Combine that answer with the two locally computed known-key values using
`singlePartyZeroSharingAt`, then continue the original adaptive computation. -/
def singlePartyZeroSharingReduction [AddCommGroup R] (F : K → C → R) (party : Fin 3)
    (known : K × K) : OracleComp C (ZeroSharing R) β → OracleComp C R β
  | .pure b => .pure b
  | .liftBind counter k =>
      .liftBind counter fun unknown =>
        singlePartyZeroSharingReduction F party known
          (k (singlePartyZeroSharingAt F party known unknown counter))

/-- **Pseudorandomness from the perspective of one corrupt party.** For every security parameter,
fix any corrupt party. Give its distinguisher the two independently uniform setup keys held by that
party and oracle access to the full zero sharing. Compare the real game, in which the remaining
key is also uniform and all three values come from `F`, with the hybrid game, in which the function
under that remaining key is uniformly random.

Let `AdmissibleView` be the intended class of such single-party distinguisher families and
`AdmissiblePRF` a class of single-key PRF distinguisher families whose coins include the two known
keys. Assume `singlePartyZeroSharingReduction` maps every admissible view family into
`AdmissiblePRF`. If `F` is PRF-secure relative to `AdmissiblePRF`, then the single-party advantage
is negligible relative to `AdmissibleView`.

Source's version: Evans, Kolesnikov and Rosulek state that the PRF-generated zero sharing is random
from the perspective of a single corrupt party and attribute the construction to Araki et al.
(2016). The source does not define these games or prove this reduction; the explicit computational
claim below is the wanted conclusion.

Source: [D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party
Computation* (§7.1.2, p. 130)][evans2018pragmatic]. -/
public theorem_wanted prfZeroSharing_singleParty_pseudorandom
    {K C R S : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    [∀ n, Fintype (R n)] [∀ n, AddCommGroup (R n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (party : ℕ → Fin 3) (F : (n : ℕ) → K n → C n → R n)
    (AdmissiblePRF :
      ((n : ℕ) → ((K n × K n) × S n) → OracleComp (C n) (R n) Bool) → Prop)
    (AdmissibleView :
      ((n : ℕ) → S n → K n × K n → OracleComp (C n) (ZeroSharing (R n)) Bool) → Prop)
    (hReduction : ∀ D, AdmissibleView D → AdmissiblePRF fun n state =>
      singlePartyZeroSharingReduction (F n) (party n) state.1 (D n state.2 state.1))
    (hPRF : PRFSecure F AdmissiblePRF) :
    AsymptoticallySecure
      (fun n D => singlePartyZeroSharingAdvantage (F n) (party n) D) AdmissibleView

end Cslib.Crypto.PPML.ReplicatedSharing

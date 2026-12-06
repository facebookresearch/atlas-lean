/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Rewinding

/-!
# The general forking lemma

Acceptance and forking experiments for an algorithm with an explicit uniform random tape.
-/

@[expose] public section

namespace Cslib.Crypto.GeneralForking

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- The first run succeeds when the algorithm returns a successful index and an output. -/
noncomputable def acceptanceGame {Input Coins H Output : Type*} {q : ℕ}
    [Fintype Coins] [Nonempty Coins] [Fintype H] [Nonempty H]
    (X : PMF Input) (A : Input → Coins → (Fin q → H) → Option (Fin q × Output)) :
    PMF Bool :=
  X.bind fun x => (uniformOfFintype Coins).bind fun ρ =>
    (uniformOfFintype (Fin q → H)).map fun h => (A x ρ h).isSome

/-- Rerun on the same input and coins, retaining the prefix and independently refreshing the
entire suffix. Success requires matching successful indices and distinct selected answers. -/
noncomputable def forkingGame {Input Coins H Output : Type*} {q : ℕ}
    [Fintype Coins] [Nonempty Coins] [Fintype H] [Nonempty H] [DecidableEq H]
    (X : PMF Input) (A : Input → Coins → (Fin q → H) → Option (Fin q × Output)) :
    PMF Bool :=
  X.bind fun x => (uniformOfFintype Coins).bind fun ρ =>
    (uniformOfFintype (Fin q → H)).bind fun h =>
      match A x ρ h with
      | none => PMF.pure false
      | some (j, _) => (uniformOfFintype (Fin q → H)).map fun fresh =>
          let h' := fun i => if i < j then h i else fresh i
          match A x ρ h' with
          | none => false
          | some (j', _) => decide (j = j' ∧ h j ≠ h' j)

/-- **The general forking lemma.** For `q ≥ 1` and a finite answer type `H` with at least two
answers, let `A` be a randomized algorithm with uniform coins in a finite nonempty type.
Draw the input from `X`, and draw the coins and all `q` answers uniformly and independently.
The result `none` represents failure (`J = 0`); `some (j, σ)` represents `J = j.val + 1`.
The algorithm may depend on the entire answer tape.

Let `acc` be the probability of success on the first run. On a successful run, the forking
experiment keeps the same input, coins, and answers before the selected index, independently
resamples every answer from that index onward, and reruns `A`. Sampling a fresh full tape and
using only its suffix gives precisely this suffix distribution. The fork succeeds exactly
when both runs select the same successful index and their answers there differ; their outputs
need not differ. Its probability `frk` satisfies `frk ≥ acc * (acc / q - 1 / |H|)`.

Sources: M. Bellare and G. Neven, "Multi-Signatures in the Plain Public-Key Model and a
General Forking Lemma", Proceedings of the 13th ACM Conference on Computer and Communications
Security, 2006; D. Pointcheval and J. Stern, "Security Arguments for Digital Signatures and
Blind Signatures", Journal of Cryptology, 2000. The single-challenge prerequisite is
`Cslib.Crypto.Framework.sq_sub_div_card_le_winProb_rewind`. -/
theorem_wanted generalForking {Input Coins H Output : Type*} {q : ℕ}
    [Fintype Coins] [Nonempty Coins] [Fintype H] [Nonempty H] [DecidableEq H]
    (hq : 1 ≤ q) (hH : 2 ≤ Fintype.card H) (X : PMF Input)
    (A : Input → Coins → (Fin q → H) → Option (Fin q × Output)) :
    let acc := winProb (acceptanceGame X A)
    acc * (acc / q - 1 / Fintype.card H) ≤ winProb (forkingGame X A)

end Cslib.Crypto.GeneralForking

end

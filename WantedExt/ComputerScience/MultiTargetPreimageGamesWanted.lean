/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Games

/-!
# Multi-target and one-more preimage games

Targets are messages and preimages are signatures in `Framework.SigScheme`. The finite target
space is nonempty so uniform sampling is defined. A uniform function `Fin N → M` gives independent
uniform targets, including repetitions. Success counts slots, not distinct target values.

Only oracle calls are bounded; no running-time or cryptographic security claim is made.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
-/

@[expose] public section

namespace Cslib.Crypto.Preimage

open Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- Slots for which the output supplies a verifying preimage. -/
noncomputable def solvedSlots {M PK SK S : Type*} {N : ℕ} (sg : SigScheme M PK SK S)
    (pk : PK) (targets : Fin N → M) (out : Fin N → Option S) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i => ∃ s, out i = some s ∧ sg.verify pk (targets i) s = true

/-- The ordinary multi-target experiment: output a slot and a preimage, or fail. -/
noncomputable def multiTargetGame {M PK SK S R : Type*} [Fintype M] [Nonempty M]
    (sg : SigScheme M PK SK S) (N : ℕ) (coins : PMF R)
    (A : PK → (Fin N → M) → R → Option (Fin N × S)) : PMF Bool :=
  sg.gen.bind fun kp => (uniformOfFintype (Fin N → M)).bind fun targets =>
    coins.map fun r => match A kp.1 targets r with
      | none => false
      | some (i, s) => sg.verify kp.1 (targets i) s

/-- Adaptive preimage requests on arbitrary targets, bounded along every answer path. -/
abbrev OneMoreAdversary (M PK S R : Type*) (N b : ℕ) :=
  PK → (Fin N → M) → R →
    {c : OracleComp M S (Fin N → Option S) // FreeM.IsQueryBounded b c}

/-- The one-more experiment. Every oracle answer is freshly sampled with the secret key.
The threshold is the budget plus one, regardless of how many requests were actually made. -/
noncomputable def oneMoreGame {M PK SK S R : Type*} [Fintype M] [Nonempty M]
    (sg : SigScheme M PK SK S) (N b : ℕ) (coins : PMF R)
    (A : OneMoreAdversary M PK S R N b) : PMF Bool :=
  sg.gen.bind fun kp => (uniformOfFintype (Fin N → M)).bind fun targets =>
    coins.bind fun r =>
      (FreeM.evalPMF (sg.sign kp.2) (A kp.1 targets r).val).map fun out =>
        decide (b + 1 ≤ (solvedSlots sg kp.1 targets out).card)

/-- Put a single candidate in its selected slot, leaving all other slots unanswered. -/
def singleSlot {S : Type*} {N : ℕ} (out : Option (Fin N × S)) : Fin N → Option S :=
  fun i => out.bind fun p => if p.1 = i then some p.2 else none

/-- A multi-target adversary as a one-more adversary making no preimage requests. -/
def toOneMore {M PK S R : Type*} {N : ℕ}
    (A : PK → (Fin N → M) → R → Option (Fin N × S)) :
    OneMoreAdversary M PK S R N 0 :=
  fun pk targets r =>
    ⟨.pure (singleSlot (A pk targets r)), FreeM.isQueryBounded_pure 0 _⟩

/-- **Multi-target and one-more preimage experiments.** Let `sg` describe a possibly many-to-one
map `f` with domain `domain`: verification accepts exactly domain elements mapping to the target,
and its correct signing algorithm is the secret-key preimage sampler. Honest oracle answers
are valid preimages. The one-more experiment accepts at least `b + 1` solved challenge slots and
has success probability zero when `N ≤ b`. Every ordinary multi-target adversary embeds into
budget zero with exactly the same outcome distribution, hence without probability loss.

No injectivity assumption is imposed on `f`. The target type is finite and nonempty; requests may
name any target, including targets outside the challenge vector. Repeated target values occupy
distinct slots. These experiments motivate hash-and-sign signatures and anonymous-token issuance;
their security is a separate question.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023. -/
theorem_wanted multiTarget_oneMore {M PK SK S : Type*} [Fintype M] [Nonempty M]
    (sg : SigScheme M PK SK S) (f : PK → S → M) (domain : PK → Set S)
    (hverify : ∀ pk y x, sg.verify pk y x = true ↔ x ∈ domain pk ∧ f pk x = y)
    (hcorrect : sg.Correct) :
    (∀ kp ∈ sg.gen.support, ∀ y, ∀ x ∈ (sg.sign kp.2 y).support,
      x ∈ domain kp.1 ∧ f kp.1 x = y) ∧
    (∀ (N b : ℕ) (R : Type*) (coins : PMF R) (A : OneMoreAdversary M PK S R N b),
      N ≤ b → winProb (oneMoreGame sg N b coins A) = 0) ∧
    (∀ (N : ℕ) (R : Type*) (coins : PMF R)
      (A : PK → (Fin N → M) → R → Option (Fin N × S)),
      oneMoreGame sg N 0 coins (toOneMore A) = multiTargetGame sg N coins A)

end Cslib.Crypto.Preimage

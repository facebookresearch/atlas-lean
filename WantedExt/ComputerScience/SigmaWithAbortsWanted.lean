/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Identification.Sigma

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

/-- Every non-aborting honest response on a valid statement–witness pair is accepted. -/
def CompleteUpToAborts {X W K Cm Ch Z : Type*}
    (P : SigmaProtocol X W K Cm Ch (Option Z)) : Prop :=
  ∀ x w, P.Rel x w → ∀ k c z, P.respond x w k c = some z →
    P.verify x (P.commit x w k) c (some z) = true

/-- The fixed-challenge honest view, with aborted commitments erased and abort mass retained. -/
noncomputable def acceptedView {X W K Cm Ch Z : Type*} [Fintype K] [Nonempty K]
    (P : SigmaProtocol X W K Cm Ch (Option Z)) (x : X) (w : W) (c : Ch) :
    PMF (Option (Cm × Z)) :=
  (P.challengeTranscript x w c).map fun tz => tz.2.map fun z => (tz.1, z)

/-- A statement-and-challenge simulator exactly reproduces the honest accepted view. -/
def NonAbortSpecialHVZK {X W K Cm Ch Z : Type*} [Fintype K] [Nonempty K]
    (P : SigmaProtocol X W K Cm Ch (Option Z)) : Prop :=
  ∃ sim : X → Ch → PMF (Option (Cm × Z)),
    ∀ x w, P.Rel x w → ∀ c, P.acceptedView x w c = sim x c

/-- **Sigma protocols with aborts: transcript reconstruction.** For a fixed challenge,
the accepted view preserves the mass of every non-aborting commitment–response pair.
The mass of aborting runs with commitment `t` is the commitment marginal at `t` minus
the sum of these non-aborting masses. Thus the accepted view and commitment marginal
determine the full fixed-challenge transcript law, including aborted commitments.

The commitment marginal samples `P.commit x w` on uniform prover coins and is independent
of the challenge. The response `some z` represents an answer and `none` an abort.
`CompleteUpToAborts` requires acceptance of every non-aborting honest answer on a valid
statement–witness pair. `NonAbortSpecialHVZK` requires a statement-and-challenge simulator
for the accepted view, with abort probability retained and without conditioning on success.

Only prover coins are required to be finite and nonempty, as in `challengeTranscript`.
The challenge is fixed here; commitments and responses need not be finite. Masses and
subtraction are in `ℝ≥0∞`; the non-aborting sum is bounded by the commitment marginal.
The reconstruction identity holds for every statement and witness, without a relation,
completeness, or zero-knowledge hypothesis.

Sources: V. Lyubashevsky, "Fiat-Shamir with Aborts: Applications to Lattice and
Factoring-Based Signatures", ASIACRYPT 2009; V. Lyubashevsky, "Lattice Signatures without
Trapdoors", EUROCRYPT 2012; M. Barbosa et al., "Fixing and Mechanizing the Security Proof
of Fiat-Shamir with Aborts and Dilithium", IACR ePrint 2023/246. -/
theorem_wanted sigmaProtocolWithAborts_reconstruction {X W K Cm Ch Z : Type*}
    [Fintype K] [Nonempty K] (P : SigmaProtocol X W K Cm Ch (Option Z))
    (x : X) (w : W) (c : Ch) (t : Cm) :
    (∀ z : Z, P.challengeTranscript x w c (t, some z) =
      P.acceptedView x w c (some (t, z))) ∧
    P.challengeTranscript x w c (t, none) =
      ((Cslib.Probability.PMF.uniformOfFintype K).map (P.commit x w)) t -
        ∑' z : Z, P.acceptedView x w c (some (t, z))

end Cslib.Crypto.Identification.SigmaProtocol

end

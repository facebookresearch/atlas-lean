/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.SigmaLanguageReduction.Basic

/-!
# Transfer of Sigma-protocol properties along a language reduction

A language reduction from `R` to `P.Rel` maps valid witnesses forward and reflects witness
existence from `g x` to `x`. Forward preservation alone transfers completeness and, with finite
nonempty uniform prover coins, perfect special honest-verifier zero knowledge. Two accepting
transcripts with a common commitment and different challenges pass the same verifier at `g x`:
source special soundness then gives a witness there. Reflection gives existence at `x`, while a
specified map back taking witnesses at `g x` to witnesses at `x` gives special soundness for `R`.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  January 2023, §20.2, p. 829 (conditions (i) and (ii) and the transfer argument);
  §19.4, Definitions 19.3–19.5 (protocol properties). We use the CSLibExt predicates: equality
  of distributions at each fixed challenge for valid pairs, without a runtime bound or a
  simulator-acceptance requirement for statements without a witness.
-/

public section

namespace Cslib.Crypto.Identification.SigmaProtocol

variable {X W X' W' K Cm Ch Z : Type*}

/-- **Transfer of Sigma-protocol properties along a language reduction** (Boneh and Shoup,
§20.2, p. 829). Let `Q` be derived from `P` with relation `R`, statement map `g` and witness map
`f`. If `R x w` implies `P.Rel (g x) (f x w)` for every `x, w`, then completeness of `P` gives
completeness of `Q`, and with finite nonempty uniform prover coins, perfect special HVZK of `P`
with `sim` gives perfect special HVZK of `Q` with `fun x e => sim (g x) e`. No reflection of
witness existence is needed for these implications.

If `P` is specially sound with `ext`, two accepting transcripts of `Q` for `x` with the same
commitment and different challenges give a witness for `g x` via `ext`. If witness existence at
`g x` implies witness existence at `x` for every `x`, such transcripts imply a witness exists for
`R` at `x`. To get special soundness for `R` by composition, a map `back x` taking each valid
witness for `g x` to a valid witness for `x` is supplied. These statements assert no runtime
bounds and impose no finiteness assumption on challenges. -/
theorem derive_properties (P : SigmaProtocol X' W' K Cm Ch Z)
    (R : X → W → Prop) (g : X → X') (f : X → W → W') :
    let Q := P.derive R g f
    ((∀ x w, R x w → P.Rel (g x) (f x w)) →
      (P.Complete → Q.Complete) ∧
      (∀ [Fintype K] [Nonempty K] (sim : X' → Ch → PMF (Cm × Z)),
        P.SpecialHVZK sim → Q.SpecialHVZK (fun x e => sim (g x) e))) ∧
    (∀ ext, P.SpecialSound ext →
      (∀ x a e z e' z', e ≠ e' → Q.verify x a e z = true → Q.verify x a e' z' = true →
        P.Rel (g x) (ext (g x) a e z e' z') ∧
          ((∀ y, (∃ w', P.Rel (g y) w') → ∃ w, R y w) → ∃ w, R x w)) ∧
      (∀ back : X → W' → W, (∀ x w', P.Rel (g x) w' → R x (back x w')) →
        Q.SpecialSound (fun x a e z e' z' => back x (ext (g x) a e z e' z')))) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro forward
    constructor
    · intro hComplete
      apply ((P.derive R g f).complete_iff).2
      intro x w hw k e
      simpa only [derive_verify, derive_commit, derive_respond] using
        P.complete_iff.1 hComplete (g x) (f x w) (forward x w ((P.derive_rel_iff R g f x w).1 hw))
          k e
    · intro _ _ sim hSim
      apply ((P.derive R g f).specialHVZK_iff).2
      intro x w hw e
      calc
        (P.derive R g f).challengeTranscript x w e = P.challengeTranscript (g x) (f x w) e := by
          simp only [challengeTranscript_eq_map, derive_commit, derive_respond]
        _ = sim (g x) e :=
          P.specialHVZK_iff.1 hSim (g x) (f x w) (forward x w ((P.derive_rel_iff R g f x w).1 hw)) e
  · intro ext hSound
    have extracts x a e z e' z' (he : e ≠ e')
        (h₁ : (P.derive R g f).verify x a e z = true)
        (h₂ : (P.derive R g f).verify x a e' z' = true) :
        P.Rel (g x) (ext (g x) a e z e' z') :=
      (P.specialSound_iff ext).1 hSound (g x) a e z e' z' he
        (by simpa only [derive_verify] using h₁) (by simpa only [derive_verify] using h₂)
    constructor
    · intro x a e z e' z' he h₁ h₂
      have hw := extracts x a e z e' z' he h₁ h₂
      exact ⟨hw, fun reflect => reflect x ⟨_, hw⟩⟩
    · intro back hBack
      apply ((P.derive R g f).specialSound_iff _).2
      intro x a e z e' z' he h₁ h₂
      exact (P.derive_rel_iff R g f x _).2 (hBack x _ (extracts x a e z e' z' he h₁ h₂))

end Cslib.Crypto.Identification.SigmaProtocol

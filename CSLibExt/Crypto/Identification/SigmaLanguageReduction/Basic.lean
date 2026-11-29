/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.Sigma

/-!
# Deriving a Sigma protocol by mapping statements and witnesses

`SigmaProtocol.derive` keeps the new relation and the original coin and message types.
The prover maps both its statement and its witness; the verifier maps only its statement.
The construction is defined even when the maps do not preserve witnesses. The named transfer
lemmas distinguish forward preservation, extraction at the mapped statement, reflection of
witness existence, and composition with a supplied witness map back.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  January 2023, §20.2, p. 829 (the construction from a language reduction).
-/

public section

namespace Cslib.Crypto.Identification.SigmaProtocol

variable {X W X' W' K Cm Ch Z : Type*} (P : SigmaProtocol X' W' K Cm Ch Z)
  (R : X → W → Prop) (g : X → X') (f : X → W → W')

/-- **Deriving a Sigma protocol from statement and witness maps.** The new protocol has relation
`R`, uses the original coin, commitment, challenge and response types, runs the prover of `P` on
`(g x, f x w)` and runs its verifier on `g x`. The maps need not satisfy either condition of a
language reduction (Boneh and Shoup, §20.2, p. 829) to define this protocol. -/
def derive : SigmaProtocol X W K Cm Ch Z where
  Rel := R
  commit x w k := P.commit (g x) (f x w) k
  respond x w k e := P.respond (g x) (f x w) k e
  verify x a e z := P.verify (g x) a e z

/-- **Relation of a derived Sigma protocol.** The derived protocol relates `x` to `w` exactly
when `R x w` holds. -/
theorem derive_rel_iff (x : X) (w : W) : (P.derive R g f).Rel x w ↔ R x w := Iff.rfl

/-- **Commitment of a derived Sigma protocol.** On `x`, `w` and `k`, the commitment is that of
`P` on `g x`, `f x w` and the same coins `k`. -/
theorem derive_commit (x : X) (w : W) (k : K) :
    (P.derive R g f).commit x w k = P.commit (g x) (f x w) k := by
  rw [derive]

/-- **Response of a derived Sigma protocol.** On `x`, `w`, `k` and `e`, the response is that of
`P` on `g x`, `f x w` and the same coins `k` and challenge `e`. -/
theorem derive_respond (x : X) (w : W) (k : K) (e : Ch) :
    (P.derive R g f).respond x w k e = P.respond (g x) (f x w) k e := by
  rw [derive]

/-- **Verification in a derived Sigma protocol.** On statement `x` and transcript `(a, e, z)`,
verification is that of `P` on `g x` and the unchanged transcript `(a, e, z)`. -/
theorem derive_verify (x : X) (a : Cm) (e : Ch) (z : Z) :
    (P.derive R g f).verify x a e z = P.verify (g x) a e z := by
  rw [derive]

/-- **Completeness of the derived Sigma protocol.** If `f x w` is a valid witness for `g x`
whenever `R x w` holds and `P` is complete, the derived protocol is complete for `R`. -/
theorem derive_complete (hf : ∀ x w, R x w → P.Rel (g x) (f x w)) (hP : P.Complete) :
    (P.derive R g f).Complete := by
  intro x w hw k e
  simpa only [derive_verify, derive_commit, derive_respond] using
    hP (g x) (f x w) (hf x w ((P.derive_rel_iff R g f x w).1 hw)) k e

/-- **Perfect special HVZK of the derived Sigma protocol.** For finite nonempty uniform prover
coins, if `f x w` is a valid witness for `g x` whenever `R x w` holds and `P` has perfect special
HVZK with `sim`, the derived protocol has perfect special HVZK with `fun x e => sim (g x) e`. -/
theorem derive_specialHVZK [Fintype K] [Nonempty K] {sim : X' → Ch → PMF (Cm × Z)}
    (hf : ∀ x w, R x w → P.Rel (g x) (f x w)) (hP : P.SpecialHVZK sim) :
    (P.derive R g f).SpecialHVZK (fun x e => sim (g x) e) := by
  intro x w hw e
  calc
    (P.derive R g f).challengeTranscript x w e = P.challengeTranscript (g x) (f x w) e := by
      simp only [challengeTranscript, derive_commit, derive_respond]
    _ = sim (g x) e := hP (g x) (f x w) (hf x w ((P.derive_rel_iff R g f x w).1 hw)) e

/-- **Extraction for the mapped statement.** If `P` is specially sound with extractor `ext`,
then two accepting derived transcripts for `x` sharing a commitment and differing in challenge
make `ext` on the same transcripts and `g x` return a valid witness for `g x`. -/
theorem rel_ext_of_derive_verify_of_verify {ext : X' → Cm → Ch → Z → Ch → Z → W'}
    (hP : P.SpecialSound ext) {x : X} {a : Cm} {e e' : Ch} {z z' : Z} (he : e ≠ e')
    (h₁ : (P.derive R g f).verify x a e z = true) (h₂ : (P.derive R g f).verify x a e' z' = true) :
    P.Rel (g x) (ext (g x) a e z e' z') :=
  hP (g x) a e z e' z' he (by simpa only [derive_verify] using h₁)
    (by simpa only [derive_verify] using h₂)

/-- **Reflecting witness existence from two accepting transcripts.** If `P` is specially sound
with `ext` and a witness for `g x` implies existence of an `R`-witness for `x` for every `x`,
then two accepting derived transcripts for `x` with a shared commitment and distinct challenges
imply existence of an `R`-witness for `x`. -/
theorem exists_witness_of_derive_verify_of_verify {ext : X' → Cm → Ch → Z → Ch → Z → W'}
    (hP : P.SpecialSound ext) (reflect : ∀ x, (∃ w', P.Rel (g x) w') → ∃ w, R x w)
    {x : X} {a : Cm} {e e' : Ch} {z z' : Z} (he : e ≠ e')
    (h₁ : (P.derive R g f).verify x a e z = true) (h₂ : (P.derive R g f).verify x a e' z' = true) :
    ∃ w, R x w :=
  reflect x ⟨_, P.rel_ext_of_derive_verify_of_verify R g f hP he h₁ h₂⟩

/-- **Special soundness of the derived Sigma protocol with a witness map back.** If `P` is
specially sound with `ext` and `back x` sends witnesses for `g x` to `R`-witnesses for `x`,
then applying `back x` to the extractor's output for `g x` gives special soundness for `R`. -/
theorem derive_specialSound {ext : X' → Cm → Ch → Z → Ch → Z → W'} {back : X → W' → W}
    (hP : P.SpecialSound ext) (hBack : ∀ x w', P.Rel (g x) w' → R x (back x w')) :
    (P.derive R g f).SpecialSound (fun x a e z e' z' => back x (ext (g x) a e z e' z')) := by
  intro x a e z e' z' he h₁ h₂
  exact (P.derive_rel_iff R g f x _).2
    (hBack x _ (P.rel_ext_of_derive_verify_of_verify R g f hP he h₁ h₂))

end Cslib.Crypto.Identification.SigmaProtocol

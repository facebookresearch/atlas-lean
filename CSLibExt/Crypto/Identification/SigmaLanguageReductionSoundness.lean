/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.SigmaLanguageReduction.Basic
import CSLibExt.Crypto.Framework.Averaging

/-!
# Language reductions transfer soundness of Sigma protocols

Forward preservation of valid statement–witness pairs transfers completeness and, for finite
nonempty uniform honest prover coins, perfect special honest-verifier zero knowledge. Reflection
of witness existence transfers any statistical soundness bound for a finite nonempty uniform
challenge. In particular, source special soundness gives the derived protocol the bound
`1 / Fintype.card Ch`. There is no runtime requirement or extraction claim for the derived
protocol.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  January 2023, §20.2, p. 829 (conditions (i) and (ii) and property transfer), and
  Theorem 20.1, Eq. (20.1), and Remark 20.1, p. 824 (statistical soundness bound).
  We use the CSLibExt notion of special HVZK: distributional equality for valid pairs at each
  fixed challenge, with no efficiency or simulator-acceptance requirement on false statements.
-/

public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open Cslib.Crypto.Framework Cslib.Probability.PMF

variable {X W X' W' K Cm Ch Z : Type*}

/-- **Language reductions transfer soundness of Sigma protocols.** For the protocol `Q` derived
from `P` by using `g : X → X'` and `f : X → W → W'` to map statements and witnesses to `P`:

* If every `R`-witness maps to a valid witness for `P`, completeness transfers. With finite
  nonempty uniform prover coins, perfect special HVZK also transfers, by running the source
  simulator on `g x` at the given challenge for each valid pair.
* If existence of a `P`-witness for `g x` implies existence of an `R`-witness for `x`, every real
  statistical soundness bound `ε` for `P` on false statements transfers to `Q`. For a finite
  nonempty challenge type `Ch`, the game samples an arbitrary distribution of commitment and
  response plans, then independently samples a uniform challenge to look up the response. A plan
  contains one commitment and a response for each possible challenge; sampling the prover's coins
  in advance represents randomized provers without a runtime bound.
* Under the same reflection and challenge hypotheses, if `P` is specially sound with `ext`,
  `Q` has statistical soundness error at most `1 / Fintype.card Ch`. No witness map back is
  required, and no knowledge-soundness conclusion is asserted.

Boneh and Shoup, §20.2, p. 829, and Theorem 20.1, Eq. (20.1), p. 824. -/
theorem derive_language_properties (P : SigmaProtocol X' W' K Cm Ch Z)
    (R : X → W → Prop) (g : X → X') (f : X → W → W') :
    let Q := P.derive R g f
    ((∀ x w, R x w → P.Rel (g x) (f x w)) →
      (P.Complete → Q.Complete) ∧
      (∀ [Fintype K] [Nonempty K] (sim : X' → Ch → PMF (Cm × Z)),
        P.SpecialHVZK sim → Q.SpecialHVZK (fun x e => sim (g x) e))) ∧
    ((∀ x, (∃ w', P.Rel (g x) w') → ∃ w, R x w) →
      ∀ [Fintype Ch] [Nonempty Ch],
        let boundedBy := fun (verify : Cm → Ch → Z → Bool) (ε : ℝ) =>
          ∀ μ : PMF (Cm × (Ch → Z)),
            winProb (μ.bind fun s => (uniformOfFintype Ch).map fun e =>
              verify s.1 e (s.2 e)) ≤ ε
        (∀ ε : ℝ, (∀ x', (¬ ∃ w', P.Rel x' w') → boundedBy (P.verify x') ε) →
          ∀ x, (¬ ∃ w, R x w) → boundedBy (Q.verify x) ε) ∧
        (∀ ext, P.SpecialSound ext →
          ∀ x, (¬ ∃ w, R x w) → boundedBy (Q.verify x) (1 / Fintype.card Ch))) := by
  dsimp only
  constructor
  · intro hf
    refine ⟨P.derive_complete R g f hf, ?_⟩
    intro _ _ sim hSim
    exact P.derive_specialHVZK R g f hf hSim
  · intro reflect _ _
    have hFalse (x : X) (hx : ¬ ∃ w, R x w) : ∀ w', ¬ P.Rel (g x) w' :=
      fun w' hw' => hx (reflect x ⟨w', hw'⟩)
    constructor
    · intro ε hε x hx μ
      simpa only [derive_verify] using hε (g x) (not_exists.mpr (hFalse x hx)) μ
    · intro ext hExt x hx μ
      simp only [derive_verify]
      refine (winProb_bind_le μ _ (fun _ => PMF.pure false)
        (ε := 1 / (Fintype.card Ch : ℝ)) (by positivity) ?_).trans_eq ?_
      · intro s _
        simp only [winProb_pure, Bool.false_eq_true, ite_false, zero_add]
        have hGame : P.cheatGame (g x) (fun _ : PUnit.{1} => s.1) (fun _ => s.2) =
            (uniformOfFintype Ch).map (fun e => P.verify (g x) s.1 e (s.2 e)) := by
          rw [cheatGame, ← uniformOfFintype_map_equiv (Equiv.punitProd.{0} Ch), PMF.map_comp]
          rfl
        rw [← hGame]
        exact P.winProb_cheatGame_le hExt (hFalse x hx) _ _
      · simp

end Cslib.Crypto.Identification.SigmaProtocol

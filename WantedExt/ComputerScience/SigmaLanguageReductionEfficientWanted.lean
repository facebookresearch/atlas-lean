/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import CSLibExt.Crypto.Identification.SigmaLanguageReduction

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Probability.PMF
open scoped NNReal

/-- For a word triple `u = (index word ι, statement word s, rest r)`,
`mapStatementWord gw u = (ι, gw (ι, s), r)`: replace the statement word by `gw` applied
to the index word and the old statement word, keeping the index word and the remaining
input unchanged. -/
def mapStatementWord {α : Type} (gw : List Bool × List Bool → List Bool)
    (u : List Bool × List Bool × α) : List Bool × List Bool × α :=
  (u.1, gw (u.1, u.2.1), u.2.2)

/-- For a triple u of bitstrings, let n be the length of the bitstring returned by the budget
function at u. The simulator distribution is the law of run(u, r), where run is the supplied
evaluator and r is chosen uniformly from the bitstrings of length n. -/
noncomputable def SimulatorPMF (budget : List Bool × List Bool × List Bool → List Bool)
    (run : (List Bool × List Bool × List Bool) × List Bool → List Bool)
    (u : List Bool × List Bool × List Bool) : PMF (List Bool) :=
  (uniformOfFintype (Fin (budget u).length → Bool)).map fun r => run (u, List.ofFn r)

/-- **Efficient simulation and verification transfer along a statement map.** Let the protocols be
indexed, with bitstring encodings for the index, both statement types, commitments, challenges and
responses. At every index the honest prover uses uniform coins from a finite nonempty type, and the
commitment and response types are finite. The challenge type need not be finite. A single
deterministic polynomial-time word map, on the encoded index and new statement, agrees on all such
inputs with the statement map from the new protocol to the old one.

For simulation, assume that the witness and statement maps take every valid new pair to a valid old
pair. Suppose one polynomial-time budget function and one polynomial-time evaluator realize the
encoded simulator law on every old statement and challenge, using as many independent fair bits as
the length of the budget word. Suppose there is an exact reference law that equals the honest
commitment–response law for every valid old pair and fixed challenge, and the simulator law is
within statistical distance δᵢ of this reference there. Precomposing the budget and evaluator with
the word map on the statement leaves both polynomial-time. They realize the pulled-back simulator
law on every new statement and challenge; the pulled-back reference law is exact on valid new pairs,
and the same bound δᵢ holds there for every fixed challenge.

Independently, if one deterministic polynomial-time test agrees with the old verifier on every
encoded statement and transcript, mapping the statement first gives a polynomial-time test agreeing
with the derived verifier on every encoded statement and transcript. The witness map need not be
efficient; no efficiency assertion is made for the honest prover.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§19.4, Definitions 19.3 and 19.5, and §20.2, p. 829, for the protocol and language-reduction
construction. The indexed word-program formulation and its statistical-error bound are the
formulation here. -/
theorem_wanted derive_efficient {I : Type} (X W X' W' K Cm Ch Z : I → Type)
    [BitstringEncoding I] [∀ i, BitstringEncoding (X i)]
    [∀ i, BitstringEncoding (X' i)] [∀ i, BitstringEncoding (Cm i)]
    [∀ i, BitstringEncoding (Ch i)] [∀ i, BitstringEncoding (Z i)]
    [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    [∀ i, Fintype (Cm i)] [∀ i, Fintype (Z i)]
    (P : ∀ i, SigmaProtocol (X' i) (W' i) (K i) (Cm i) (Ch i) (Z i))
    (R : ∀ i, X i → W i → Prop) (g : ∀ i, X i → X' i)
    (f : ∀ i, X i → W i → W' i) (δ : I → ℝ≥0)
    (gw : List Bool × List Bool → List Bool) (hgw : IsPolyTime gw)
    (hEncode : ∀ i x, gw (bitEncode i, bitEncode x) = bitEncode (g i x)) :
    (∀ (hForward : ∀ i x w, R i x w → (P i).Rel (g i x) (f i x w))
        (budget : List Bool × List Bool × List Bool → List Bool)
        (run : (List Bool × List Bool × List Bool) × List Bool → List Bool)
        (sim exact : ∀ i, X' i → Ch i → PMF (Cm i × Z i))
        (hBudget : IsPolyTime budget) (hRun : IsPolyTime run)
        (hExact : ∀ i, (P i).SpecialHVZK (exact i))
        (hLaw : ∀ i x e, SimulatorPMF budget run (bitEncode i, bitEncode x, bitEncode e) =
          (sim i x e).map bitEncode)
        (hDistance : ∀ i x w, (P i).Rel x w → ∀ e,
          StatisticallyClose (sim i x e) (exact i x e) (δ i)),
        IsPolyTime (fun u => budget (mapStatementWord gw u)) ∧
        IsPolyTime (fun ur : (List Bool × List Bool × List Bool) × List Bool =>
          run (mapStatementWord gw ur.1, ur.2)) ∧
        (∀ i, ((P i).derive (R i) (g i) (f i)).SpecialHVZK
          (fun x e => exact i (g i x) e)) ∧
        (∀ i x e,
          SimulatorPMF (fun u => budget (mapStatementWord gw u))
            (fun ur : (List Bool × List Bool × List Bool) × List Bool =>
              run (mapStatementWord gw ur.1, ur.2))
            (bitEncode i, bitEncode x, bitEncode e) =
              (sim i (g i x) e).map bitEncode) ∧
        (∀ i x w, R i x w → ∀ e,
          StatisticallyClose (sim i (g i x) e) (exact i (g i x) e) (δ i))) ∧
    (∀ (verify : List Bool × List Bool × List Bool × List Bool × List Bool → Bool)
      (hVerifyTime : IsPolyTime verify)
      (hVerify : ∀ i x a e z,
        verify (bitEncode i, bitEncode x, bitEncode a, bitEncode e, bitEncode z) =
          (P i).verify x a e z),
      IsPolyTime (fun u => verify (mapStatementWord gw u)) ∧
      (∀ i x a e z,
        verify (mapStatementWord gw
          (bitEncode i, bitEncode x, bitEncode a, bitEncode e, bitEncode z)) =
            ((P i).derive (R i) (g i) (f i)).verify x a e z))

end Cslib.Crypto.Identification.SigmaProtocol

end

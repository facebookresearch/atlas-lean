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

/-- Run a word simulator with independent uniform bits, whose number is the length of
`budget u`. Polynomial-time `budget` and `run` give a uniform strict PPT algorithm: the
coin budget and the running time on every coin string are polynomially bounded. -/
noncomputable def SimulatorPMF (budget : List Bool × List Bool × List Bool → List Bool)
    (run : (List Bool × List Bool × List Bool) × List Bool → List Bool)
    (u : List Bool × List Bool × List Bool) : PMF (List Bool) :=
  (uniformOfFintype (Fin (budget u).length → Bool)).map fun r => run (u, List.ofFn r)

/-- **Efficient simulation and verification transfer along a statement map.** For an indexed
family of Sigma protocols, a uniform polynomial-time word map agreeing with `g` transfers
strict PPT special-HVZK simulation, under forward witness preservation, with the same
statistical error `δ i`. The displayed simulator first maps the statement, then uses the
original coin-budget program and simulator. Its exact reference simulator is pulled back
along `g`, and closeness is required for every valid statement and every fixed challenge.
The same word map transfers a uniform polynomial-time transcript acceptance test.

Finite nonempty prover coins are the convention of `derive_properties`; finite commitment
and response types allow CSLib's statistical-distance predicate. No finiteness assumption
on challenges is needed. The witness map `f` has no efficiency hypothesis, and no efficiency
claim is made for the honest prover.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, §§19.4 and 20.2. -/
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

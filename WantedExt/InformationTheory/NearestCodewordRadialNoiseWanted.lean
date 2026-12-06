/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.InformationTheory.RandomCodingBound

/-!
# Nearest-codeword decoding under radial noise
-/

open scoped BigOperators ENNReal

namespace InformationTheory

/-- Nearest-codeword ties under uniform messages and independent radial binary noise have
equal joint masses, reciprocal tie-size conditional success on positive-mass events,
half-error mass on every two-message tie weight slice, and certain error when the transmitted
message is not nearest. Ties count messages, including duplicate encodings. A PMF on `M`
supplies nonemptiness. The decoder minimizes Hamming distance; no monotonicity of noise mass
or independence between noise coordinates is assumed.

Source: ATLAS, *Nearest-codeword decoding under radial noise*, proof sketch;
C. Aguilar-Melchor et al., *Efficient Encryption From Random Quasi-Cyclic Codes*,
IEEE Transactions on Information Theory 64(5) (2018); C. E. Shannon,
*A Mathematical Theory of Communication*, Bell System Technical Journal (1948).
The prerequisite `MathlibExt.InformationTheory.RandomCodingBound.mlErrorProb` counts all
maximum-likelihood ties as errors; the joint law below records deterministic decoding. -/
private theorem_wanted nearestCodewordSuccessOfRadialNoise
    {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}
    (E : M → Fin n → ZMod 2) (μ : PMF M) (hμ : ∀ m m', μ m = μ m')
    (N : PMF (Fin n → ZMod 2))
    (hN : ∀ z z', hammingNorm z = hammingNorm z' → N z = N z')
    (D : (Fin n → ZMod 2) → M)
    (hD : ∀ y m, hammingDist (E (D y)) y ≤ hammingDist (E m) y) :
    let T : (Fin n → ZMod 2) → Finset M := fun y =>
      Finset.univ.filter fun m => ∀ m', hammingDist (E m) y ≤ hammingDist (E m') y
    let P := μ.bind fun m => N.map fun z => (m, E m + z)
    let A := fun (w : ℕ) y =>
      if (T y).card = 2 then (T y).filter fun m => hammingNorm (y - E m) = w else ∅
    (∀ y m m', m ∈ T y → m' ∈ T y → P (m, y) = P (m', y)) ∧
    (∀ y, 0 < (∑ m ∈ T y, (P (m, y)).toReal) →
      (P (D y, y)).toReal / (∑ m ∈ T y, (P (m, y)).toReal) = 1 / ((T y).card : ℝ)) ∧
    (∀ w, (∑ y, ∑ m ∈ (A w y).erase (D y), (P (m, y)).toReal) =
      (∑ y, ∑ m ∈ A w y, (P (m, y)).toReal) / 2) ∧
    (∀ y m, m ∉ T y → D y ≠ m)

end InformationTheory

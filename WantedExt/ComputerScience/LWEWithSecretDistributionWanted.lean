/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Gaussian.Real
public import CSLibExt.ComputerScience.LWEWithSecretDistribution

/-!
# LWE with a prescribed secret distribution

The model, its examples and the proved `lweWithSecretDistribution` live in
`CSLibExt.ComputerScience.LWEWithSecretDistribution`, which this module re-exports. This module
defines only the search success probability `secretSearchAdvantage` and the decision advantage
`secretAdvantage` for a prescribed secret law.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open Cslib.Crypto.Framework

/-- Search success probability. -/
noncomputable def secretSearchAdvantage {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (F : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Fin n → ZMod q) : ℝ :=
  winProb (secretSearchGame χs χe F)

/-- Decision advantage against the existing uniform matrix/vector experiment. -/
noncomputable def secretAdvantage {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool) : ℝ :=
  advantage (secretReal χs χe D) (lweRand D)

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

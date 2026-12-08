/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.RangeAvoidanceWanted
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

set_option autoImplicit false

namespace Cslib.RemotePointWanted

open Cslib.Circuits Cslib.RangeAvoidanceWanted

/-- An output word whose Hamming distance from every circuit output is at least `δ * m`. -/
def IsRemotePoint {σ : Signature.{0}} (ι : Interpretation σ Bool) (δ : ℝ)
    {n m : ℕ} (C : Circuit σ n m) (y : Fin m → Bool) : Prop :=
  ∀ x : Fin n → Bool, δ * (m : ℝ) ≤ (hammingDist y (C.eval ι x) : ℝ)

/-- The `δ`-remote point problem for a circuit class `𝒞`, with `0 < δ < 1/2`.
An instance is a Boolean circuit with more outputs than inputs, each output coordinate
computed by a circuit in `𝒞`, as in `classAvoid`. An answer is an output-length Boolean
word at Hamming distance at least `δ` times the output length from every circuit output.
The subtype specifies exactly the valid instance/answer pairs; zero inputs are allowed.
It also requires an answer for every instance whose output coordinates are computed by
circuits in `𝒞` and whose output length is at least `n / (1 - H(δ)) + 1`, where
`H(δ) = Real.binEntropy δ / Real.log 2` is the base-2 binary entropy.

The sufficient binary-entropy stretch bound above is derived here by counting Hamming balls.

Source: Y. Chen, Y. Huang, J. Li and H. Ren, "Range avoidance, remote point, and hard
partial truth tables via satisfying-pairs algorithms", STOC 2023, ECCC TR23-072, §1.1.2,
Problem 1.5 and the following paragraph (remote-point problem and Chernoff bound only). -/
public def_wanted remotePoint {σ : Signature.{0}}
    (ι : Interpretation σ Bool) (𝒞 : CircuitClass σ) (δ : ℝ)
    (hδpos : 0 < δ) (hδlt : δ < 1 / 2) :
    { R : (I : AvoidInstance σ) → (Fin I.m → Bool) → Prop //
      (∀ (I : AvoidInstance σ) (y : Fin I.m → Bool),
        R I y ↔ I.n < I.m ∧ OutputsIn ι 𝒞 I.circuit ∧ IsRemotePoint ι δ I.circuit y) ∧
      (∀ (I : AvoidInstance σ),
        OutputsIn ι 𝒞 I.circuit →
        (I.n : ℝ) / (1 - Real.binEntropy δ / Real.log 2) + 1 ≤ (I.m : ℝ) →
        ∃ y : Fin I.m → Bool, R I y) }

end Cslib.RemotePointWanted

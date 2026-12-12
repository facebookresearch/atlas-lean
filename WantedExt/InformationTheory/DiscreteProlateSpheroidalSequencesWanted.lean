/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace InformationTheory

open scoped BigOperators

noncomputable def spectralConcentrationMatrix (N : ℕ) (W : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun m n => if m = n then 2 * W else
    Real.sin (2 * Real.pi * W * ((m.val : ℝ) - (n.val : ℝ))) /
      (Real.pi * ((m.val : ℝ) - (n.val : ℝ)))

/-- **Slepian discrete prolate spheroidal sequences (DPSS)**, or Slepian tapers.
For `N ≥ 1` and `0 < W < 1/2`, these are a complete real orthonormal eigenbasis
`v` of the spectral-concentration matrix `T`, together with real eigenvalues
`λ` in non-increasing order, satisfying `T v k = λ k • v k`. The entries of
`T` are `2W` on the diagonal and `sin(2πW(m-n))/(π(m-n))` off the diagonal.
The basis is normalized as in Slepian's (20): `∑ n, v k n ≥ 0` and
`∑ n, (N - 1 - 2n) * v k n ≥ 0` for every `k`, with all differences taken in ℝ.

Source: D. Slepian, "Prolate spheroidal wave functions, Fourier analysis, and
uncertainty — V: The discrete case", Bell System Technical Journal 57(5)
(1978), Section 2.2, Equations (18)–(20), p. 1376,
https://doi.org/10.1002/j.1538-7305.1978.tb02104.x;
D. B. Percival and A. T. Walden, Spectral Analysis for Physical Applications
(1993), Sections 8.2–8.3, https://doi.org/10.1017/CBO9780511622762. -/
def_wanted discreteProlateSpheroidalSequences (N : ℕ) (W : ℝ)
    (hN : 1 ≤ N) (hW : W ∈ Set.Ioo 0 (1 / 2)) :
    { data : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) × (Fin N → ℝ) //
      Antitone data.2 ∧
      (∀ k : Fin N,
        (spectralConcentrationMatrix N W).mulVec (fun n => data.1 k n) =
          fun n => data.2 k * data.1 k n) ∧
      (∀ k : Fin N,
        0 ≤ ∑ n : Fin N, data.1 k n ∧
        0 ≤ ∑ n : Fin N,
          ((N : ℝ) - 1 - 2 * (n.val : ℝ)) * data.1 k n) }

end InformationTheory

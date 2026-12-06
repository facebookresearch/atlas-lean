/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Logic.PseudoCalibration

/-! # Pseudo-calibration for planted clique -/

@[expose] public section

namespace MathlibExt.Logic.PseudoCalibrationWanted

open scoped BigOperators
open MathlibExt.Logic.PseudoCalibration

/-- Pseudo-calibration for planted clique: the reconstructed moments have the normalized
Fourier coefficients of the independent-inclusion planted law on retained terms, and zero
coefficients beyond the vertex cutoff. The planted mixed moment is
`(ω / n) ^ |V(T) ∪ S|`. Consequently the null average of the linear pseudo-expectation fools
every test whose nonzero Fourier terms satisfy `|S| ≤ d` and `|V(T) ∪ S| ≤ τ`.
Here the degree bound is built into `Monomial n d`. The conditions `0 < n` and `0 ≤ ω ≤ n`
ensure that the independent-inclusion law is a probability distribution.

The cutoff counts vertices: a matching touching more than `τ` vertices is excluded regardless
of its edge degree. For `S = ∅`, its averaged truncated moment against its character is zero,
whereas its planted moment is positive when `ω > 0`.

Source: B. Barak, S. B. Hopkins, J. A. Kelner, P. K. Kothari, A. Moitra and A. Potechin,
*A nearly tight sum-of-squares lower bound for the planted clique problem*, SIAM Journal on
Computing 48(2), 2019, https://doi.org/10.1137/17M1138236; arXiv:1604.03084v2, §2.1,
Definition 5.1, Lemmas 5.2–5.3 and Appendix A.1 (with its vertex cutoff).
-/
public theorem_wanted pseudoCalibration (n d τ : ℕ) (ω : ℝ)
    (hn : 0 < n) (hω : 0 ≤ ω) (hωn : ω ≤ n) :
    (∀ (S : Monomial n d) (T : Finset (Fin (edgeCount n))),
      BooleanCube.boolFourierCoeff (edgeCount n)
          (fun b => moment n ω τ S.val (graphOfCube n b)) T =
        (if (vertices n T ∪ S.val).card ≤ τ then
          plantedMean n ω (fun G K => character n T G * monomialValue n S.val K)
        else 0) ∧
      plantedMean n ω (fun G K => character n T G * monomialValue n S.val K) =
        (ω / n) ^ (vertices n T ∪ S.val).card ∧
      nullMean n (fun G => moment n ω τ S.val G * character n T G) =
        truncatedCoefficient n ω τ S.val T) ∧
    (∀ c : Monomial n d → Finset (Fin (edgeCount n)) → ℝ,
      (∀ S T, c S T ≠ 0 → (vertices n T ∪ S.val).card ≤ τ) →
      nullMean n (fun G =>
        pseudoExpectation n d ω τ G (fun S => ∑ T, c S T * character n T G)) =
      plantedMean n ω (fun G K =>
        polynomialValue n d (fun S => ∑ T, c S T * character n T G) K))

end MathlibExt.Logic.PseudoCalibrationWanted

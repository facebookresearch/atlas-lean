/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import MathlibExt.Analysis.Matrix.NormalSpectralTheorem

/-!
# Traceless Hermitian matrices are commutators of small Hermitian matrices — wishlist

This file records, as a `theorem_wanted` declaration, the balanced-commutator lemma used in
the Solovay–Kitaev algorithm: a traceless Hermitian `d × d` matrix `H` is `-i` times the
commutator of two traceless Hermitian matrices whose operator norms are at most
`d ^ (1 / 4) * √((d - 1) / 2) * √‖H‖`.

Matrix norms are the Euclidean operator norm (`Matrix.Norms.L2Operator`), as in the source.
The proof diagonalizes `H` (the spectral theorem,
`Matrix.exists_unitary_diagonal_of_isStarNormal`, or Mathlib's
`Matrix.IsHermitian.spectral_theorem`) and passes to a Fourier-conjugate basis.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace MathlibExt.QuantumInformation.TracelessHermitianCommutatorWanted

/-- **A traceless Hermitian matrix is a commutator of small Hermitian matrices.** Let `d ≥ 2`
and let `H` be a traceless Hermitian `d × d` complex matrix. Then there are traceless Hermitian
`d × d` complex matrices `F` and `G` with `[F, G] = F G - G F = i H` and
`‖F‖, ‖G‖ ≤ d ^ (1 / 4) * ((d - 1) / 2) ^ (1 / 2) * √‖H‖`, where `‖·‖` is the operator norm
(the Euclidean operator norm, `Matrix.Norms.L2Operator`).

Source: C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*, Quantum Inf. Comput.
6 (2006), 81–95, arXiv:quant-ph/0505030, Section 5.2, Lemma 2 and its proof,
equations (24)–(31). -/
public theorem_wanted traceless_hermitian_eq_commutator_of_norm_le
    {d : ℕ} (hd : 2 ≤ d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃ F G : Matrix (Fin d) (Fin d) ℂ,
      F.IsHermitian ∧ G.IsHermitian ∧ F.trace = 0 ∧ G.trace = 0 ∧
      F * G - G * F = Complex.I • H ∧
      ‖F‖ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖ ∧
      ‖G‖ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖

end MathlibExt.QuantumInformation.TracelessHermitianCommutatorWanted

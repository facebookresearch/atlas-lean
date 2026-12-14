/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Resolvent Schur complement and Ward identities

This file states the elementary resolvent identities for a finite Hermitian matrix at a spectral
parameter in the upper half-plane: invertibility of the shifted matrix, the diagonal Schur
complement formula, two off-diagonal formulas, removal of one principal index, and the Ward
identity.

## References

* [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
  (Lemma 7.2 and (7.7), pp. 36–37; Lemma 8.3, pp. 49–50)][erdosYau2017dynamical].
* [L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a general class
  of random matrices* (§4, Lemma 4.5; §5.1, (5.6); p. 37)][erdosKnowlesYauYin2013local].
-/

@[expose] public section

open scoped BigOperators Matrix

namespace MathlibExt.Probability.ResolventIdentities

/-- The indices remaining after removing the finite set `T`.

Source: [L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a
 general class of random matrices* (Definition 4.1, p. 11)][erdosKnowlesYauYin2013local]. -/
abbrev minorIndex {N : ℕ} (T : Finset (Fin N)) := {i : Fin N // i ∉ T}

/-- The principal minor obtained by removing the rows and columns indexed by `T`.

The wanted statements below use singleton `T`. Erdős and Yau remove the row and column to form
`H^[i]`; Erdős, Knowles, Yau and Yin instead zero the rows and columns in their Definition 4.1.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 (§7.1.1, p. 36)][erdosYau2017dynamical]. -/
def principalMinor {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) :
    Matrix (minorIndex T) (minorIndex T) ℂ :=
  H.submatrix Subtype.val Subtype.val

/-- The resolvent `(H - zI)⁻¹` of a finite complex matrix.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 (§7.1.1, p. 36)][erdosYau2017dynamical]. -/
noncomputable def resolvent {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (H - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹

/-- The resolvent of the principal minor obtained by removing `T`.

For singleton `T`, (7.5) identifies this removed-minor resolvent with the surviving entries of the
zeroed-row-and-column convention used by Erdős, Knowles, Yau and Yin.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 ((7.5), p. 37)][erdosYau2017dynamical]. -/
noncomputable def minorResolvent {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (T : Finset (Fin N)) : Matrix (minorIndex T) (minorIndex T) ℂ :=
  (principalMinor H T - z • (1 : Matrix (minorIndex T) (minorIndex T) ℂ))⁻¹

/-- The denominator in the diagonal Schur complement formula for a resolvent entry.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 (Lemma 7.2, p. 36; (7.7), p. 37)][erdosYau2017dynamical]. -/
noncomputable def schurDenominator {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (i : Fin N) : ℂ :=
  H i i - z -
    ∑ a : minorIndex ({i} : Finset (Fin N)), ∑ b : minorIndex ({i} : Finset (Fin N)),
      H i a.1 * minorResolvent H z {i} a b * H b.1 i

/-- Regard an index `j ≠ i` as an index of the principal minor with `i` removed.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 (omitted-index notation in Lemma 8.3, pp. 49–50)][erdosYau2017dynamical]. -/
def minorIndexOfNe {N : ℕ} {i j : Fin N} (h : j ≠ i) :
    minorIndex ({i} : Finset (Fin N)) :=
  ⟨j, by simpa [minorIndex] using h⟩

/-- For a Hermitian matrix and a spectral parameter in the upper half-plane, `H - zI` is
invertible.

`_hN` restates the page's setting `N ≥ 2`; invertibility does not need it.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 (spectral decomposition with real eigenvalues, p. 50)][erdosYau2017dynamical]. -/
theorem_wanted resolvent_shift_det_isUnit {N : ℕ} (_hN : 2 ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (H - z • (1 : Matrix (Fin N) (Fin N) ℂ)).det

/-- **Diagonal Schur complement formula.** For a Hermitian matrix and a spectral parameter in the
upper half-plane, the Schur denominator has strictly negative imaginary part, and its reciprocal
is the corresponding diagonal resolvent entry.

`_hN` restates the page's setting `N ≥ 2`; the formula also holds for `N = 1`.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 (Lemma 7.2, p. 36; (7.7), p. 37)][erdosYau2017dynamical]. -/
theorem_wanted resolvent_diagonal_schur {N : ℕ} (_hN : 2 ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i : Fin N) :
    (schurDenominator H z i).im < 0 ∧
      resolvent H z i i = (schurDenominator H z i)⁻¹

/-- Every diagonal entry of the resolvent of a Hermitian matrix at a spectral parameter in the
upper half-plane has strictly positive imaginary part.

`_hN` restates the page's setting `N ≥ 2`; positivity does not need it.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 (spectral-decomposition proof of (8.3), p. 50)][erdosYau2017dynamical]. -/
theorem_wanted resolvent_diagonal_im_pos {N : ℕ} (_hN : 2 ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i : Fin N) : 0 < (resolvent H z i i).im

/-- **Off-diagonal resolvent identities.** An off-diagonal resolvent entry may be expanded using
its diagonal entry and the resolvent of the principal minor obtained by deleting either endpoint.

`_hN` restates the page's setting `N ≥ 2`; the identities do not need it.

Source: [L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a
 general class of random matrices* (Lemma 4.5, (4.7), p. 12)][erdosKnowlesYauYin2013local]. -/
theorem_wanted resolvent_offDiagonal {N : ℕ} (_hN : 2 ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    {i j : Fin N} (hij : i ≠ j) :
    resolvent H z i j =
        -resolvent H z i i *
          ∑ a : minorIndex ({i} : Finset (Fin N)),
            H i a.1 * minorResolvent H z {i} a (minorIndexOfNe hij.symm) ∧
      resolvent H z i j =
        -resolvent H z j j *
          ∑ b : minorIndex ({j} : Finset (Fin N)),
            minorResolvent H z {j} (minorIndexOfNe hij) b * H b.1 j

/-- **One-index minor-removal identity.** Removing an index `k` changes a resolvent entry by the
rank-one term `Gᵢₖ Gₖⱼ / Gₖₖ`; the diagonal denominator is nonzero.

`_hN` restates the page's setting `N ≥ 2`; the identity does not need it. `_hij` restates the
page's assumption that `i`, `j`, and `k` are distinct; the cited identity also allows `i = j`.

Source: [L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a
 general class of random matrices* (Lemma 4.5, (4.6), p. 12)][erdosKnowlesYauYin2013local]. -/
theorem_wanted resolvent_minorRemoval {N : ℕ} (_hN : 2 ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    {i j k : Fin N} (_hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    resolvent H z k k ≠ 0 ∧
      resolvent H z i j -
          minorResolvent H z {k} (minorIndexOfNe hik) (minorIndexOfNe hjk) =
        resolvent H z i k * resolvent H z k j / resolvent H z k k

/-- **Ward identity.** The squared Euclidean norm of row `i` of the resolvent is its diagonal
imaginary part divided by the imaginary part of the spectral parameter.

`_hN` restates the page's setting `N ≥ 2`; the identity does not need it.

Source: [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*
 (Lemma 8.3(iii), (8.3), pp. 49–50)][erdosYau2017dynamical]. -/
theorem_wanted resolvent_ward {N : ℕ} (_hN : 2 ≤ N) (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    (∑ j : Fin N, ‖resolvent H z i j‖ ^ (2 : ℕ)) = (resolvent H z i i).im / z.im

end MathlibExt.Probability.ResolventIdentities

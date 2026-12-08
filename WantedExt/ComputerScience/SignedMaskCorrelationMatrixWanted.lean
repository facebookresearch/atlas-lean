/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.PilingUp
public import CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC
public import Cslib.Probability.PMF
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Signed mask-correlation matrices

Integer Walsh entries and rational signed correlations for deterministic binary maps.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey.MaskCorrelation

open Cslib.Crypto.SymmetricKey.PilingUp

/-- For a map $S$ from $n$-bit to $m$-bit vectors, the integer Walsh matrix has input masks $u$ as
rows and output masks $v$ as columns. Its entry $W_S(u,v)$ is the sum over all $n$-bit inputs $x$ of
$+1$ if $u\cdot x=v\cdot S(x)$ and $-1$ otherwise, with both dot products taken modulo two. -/
noncomputable def walshMatrix {n m : ℕ} (S : (Fin n → Bool) → (Fin m → Bool)) :
    Matrix (Fin n → Bool) (Fin m → Bool) ℤ :=
  Matrix.of fun u v =>
    ∑ x : Fin n → Bool, (-1 : ℤ) ^ (parity u x ^^ parity v (S x)).toNat

/-- For a map $S$ from $n$-bit to $m$-bit vectors, the rational signed correlation at input mask $u$
and output mask $v$ is $C_S(u,v)=W_S(u,v)/2^n$, where $W_S(u,v)$ is the number of inputs on which
the two masked parities agree minus the number on which they disagree. -/
noncomputable def correlationMatrix {n m : ℕ} (S : (Fin n → Bool) → (Fin m → Bool)) :
    Matrix (Fin n → Bool) (Fin m → Bool) ℚ :=
  Matrix.of fun u v => (walshMatrix S u v : ℚ) / 2 ^ n

/-- **Signed mask-correlation matrix of a binary map.** For positive dimensions and any
deterministic binary map, each rational matrix entry, viewed in the reals, is the normalized
Fourier–Walsh coefficient of the output-component sign function at the input mask's support.
It is also the correlation of the parity-error bit under uniform input. If `p` is the
probability that the parities agree, the signed correlation is `2 * p - 1` and the signed
bias is `p - 1 / 2`, half the correlation. Both zero masks are allowed; no condition is
imposed on the output distribution or invertibility of the map.

Sources: J. Daemen, R. Govaerts and J. Vandewalle, “Correlation Matrices”, Definition 1
and §4, https://doi.org/10.1007/3-540-60590-8_21 (with the mask index order transposed);
J. Daemen, *Cipher and Hash Function Design*, §5.4.2;
C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, §2.3 and §3.4. -/
theorem_wanted signedMaskCorrelationMatrix_spec (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : (Fin n → Bool) → (Fin m → Bool)) (u : Fin n → Bool) (v : Fin m → Bool) :
    let μ := (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map
      (fun x => parity u x ^^ parity v (S x))
    let p := (μ false).toReal
    (correlationMatrix S u v : ℝ) =
        StatMech.Probability.khc_fourierCoeff (fun x => bitSign (parity v (S x)))
          (Finset.univ.filter fun i => u i) ∧
      (correlationMatrix S u v : ℝ) = correlation μ ∧
      (correlationMatrix S u v : ℝ) = 2 * p - 1 ∧
      bias μ = p - 1 / 2 ∧
      (correlationMatrix S u v : ℝ) = 2 * bias μ

end Cslib.Crypto.SymmetricKey.MaskCorrelation

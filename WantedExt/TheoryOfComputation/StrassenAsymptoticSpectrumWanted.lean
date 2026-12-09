/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.FiniteTensor

set_option autoImplicit false

@[expose] public section

open scoped NNReal
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

namespace Cslib.Complexity.Algebraic.AsymptoticSpectrum

universe u

/-- **Asymptotic spectrum and asymptotic rank data.** The data the asymptotic spectrum of tensors
specifies over a field `K`: the spectrum, as a set of maps from tensors to `ℝ≥0`, the subrank, and
the asymptotic rank and subrank, each with its defining property. Maps on isomorphism classes are
represented by maps constant on factorwise linear isomorphisms. -/
structure AsymptoticSpectrumData (K : Type u) [Field K] where
  spectrum : Set (FiniteTensor K → ℝ≥0)
  spectrum_spec : ∀ f : FiniteTensor K → ℝ≥0, f ∈ spectrum ↔
    (∀ S T, IsIsomorphic S T → f S = f T) ∧
    (∀ S T, IsRestriction S T → f S ≤ f T) ∧
    (∀ S T, f (tensorProduct S T) = f S * f T) ∧
    (∀ S T, f (tensorDirectSum S T) = f S + f T) ∧
    (∀ r : ℕ, f (diagonalTensor K r) = r)
  subrank : FiniteTensor K → ℕ
  subrank_spec : ∀ T,
    IsRestriction (diagonalTensor K (subrank T)) T ∧
      ∀ r : ℕ, IsRestriction (diagonalTensor K r) T → r ≤ subrank T
  asymptoticRank : FiniteTensor K → ℝ≥0
  asymptoticRank_spec : ∀ T,
    Filter.Tendsto
      (fun n : ℕ ↦ Real.rpow (tensorRank (tensorPower T (n + 1)).value : ℝ)
        (1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (asymptoticRank T : ℝ))
  asymptoticSubrank : FiniteTensor K → ℝ≥0
  asymptoticSubrank_spec : ∀ T,
    Filter.Tendsto
      (fun n : ℕ ↦ Real.rpow (subrank (tensorPower T (n + 1)) : ℝ)
        (1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (asymptoticSubrank T : ℝ))

/-- Strassen's asymptotic spectrum consists of the nonnegative real-valued maps on
isomorphism classes of finite-dimensional tensors over a field that are monotone under
restriction, multiplicative under tensor product, additive under direct sum, and send the
diagonal tensor with `r` summands to `r`. Subrank is the largest diagonal tensor restricting
to a tensor. Asymptotic rank and asymptotic subrank are the limits of the positive tensor
powers' ranks and subranks, respectively, raised to the reciprocal of the power.

Sources: V. Strassen, "The asymptotic spectrum of tensors", Journal für die reine und
angewandte Mathematik 384 (1988), 102–152; M. Christandl, P. Vrana and J. Zuiddam,
"Universal points in the asymptotic spectrum of tensors", Journal of the American
Mathematical Society 36 (2023), arXiv:1709.07851. -/
def_wanted strassenAsymptoticSpectrum (K : Type u) [Field K] : AsymptoticSpectrumData K

end Cslib.Complexity.Algebraic.AsymptoticSpectrum

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier entropy on the Boolean cube

The spectral sample has probability mass $\hat f(S)^2$ at $S$. Parseval's identity normalises
these weights because the signed values of a Boolean function have square one. Its Fourier
entropy is the existing finite Shannon entropy, in bits.

## References

* Ryan O'Donnell, John Wright, and Yuan Zhou, *The Fourier Entropy–Influence Conjecture for
  certain classes of Boolean functions*, ICALP 2011, Sections 1 and 2.1.
  https://www.cs.cmu.edu/~odonnell/papers/fei.pdf
-/

@[expose] public section

namespace BooleanCube

open scoped BigOperators

/-- **Law of the spectral sample of a Boolean function.** Let $f$ be a function on the
$n$-dimensional Boolean cube with Boolean values. Encode `true` as $1$ and `false` as $-1$,
both for each input coordinate and for the output. The probability at a subset $S$ of the
$n$ coordinates is $\hat f(S)^2$, where $\hat f(S)$ is the uniform average of the signed
output times the product of the signed inputs in $S$. A zero coefficient gives zero mass,
and Parseval's identity makes the total mass over all subsets one. -/
noncomputable def spectralSample {n : ℕ} (f : BoolCube n → Bool) : PMF (Finset (Fin n)) :=
  PMF.ofFintype (fun S => ENNReal.ofReal (boolFourierCoeff n (cubeVal ∘ f) S ^ 2)) (by
    have hval (x : BoolCube n) : cubeVal (f x) ^ 2 = 1 := by
      cases f x <;> norm_num [cubeVal]
    have hsum : ∑ S, boolFourierCoeff n (cubeVal ∘ f) S ^ 2 = 1 := by
      rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
      simp [Function.comp_def, hval]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), hsum, ENNReal.ofReal_one])

/-- **Mass at a coordinate subset of the spectral sample.** Let $f$ be a Boolean-valued
function on the $n$-dimensional Boolean cube, and let $S$ be a subset of its $n$ coordinates.
Encode `true` as $1$ and `false` as $-1$ for both the inputs and the output. Let $\hat f(S)$
be the uniform average over the cube of the signed output times the product of the signed
inputs in $S$. The spectral sample assigns mass $\hat f(S)^2$ to $S$, so a zero Fourier
coefficient gives zero mass. -/
@[simp] theorem spectralSample_apply {n : ℕ} (f : BoolCube n → Bool) (S : Finset (Fin n)) :
    spectralSample f S = ENNReal.ofReal (boolFourierCoeff n (cubeVal ∘ f) S ^ 2) := by
  simp only [spectralSample, PMF.ofFintype_apply]

/-- **Fourier entropy of a Boolean function.** Encode `true` as $1$ and `false` as $-1$ for
both the inputs and output of a Boolean function on the $n$-dimensional cube. For each
subset $S$ of the $n$ coordinates let $\hat f(S)$ be the uniform average of the signed
output times the product of the signed inputs in $S$. The Fourier (or spectral) entropy
is the Shannon entropy in bits of the distribution with mass $\hat f(S)^2$ at $S$:
$\sum_{S \subseteq \{i \in \mathbb{N} : i < n\}} \hat f(S)^2 \log_2(1/\hat f(S)^2)$, with zero
weights contributing zero.

Source: O'Donnell, Wright, and Zhou, *The Fourier Entropy–Influence Conjecture for certain
classes of Boolean functions*, ICALP 2011, Sections 1, 2, and 2.1. -/
noncomputable def fourierEntropy {n : ℕ} (f : BoolCube n → Bool) : ℝ :=
  InformationTheory.shannonEntropy (spectralSample f)

/-- **Squared-coefficient formula for Fourier entropy.** For a Boolean function on the
$n$-dimensional cube, encode `true` as $1$ and `false` as $-1$ on both inputs and output.
For every subset $S$ of the $n$ coordinates let $\hat f(S)$ be the uniform average of the
signed output times the product of the signed inputs in $S$. Fourier entropy in bits is
the sum of $\hat f(S)^2\log_2(1/\hat f(S)^2)$ over all such subsets, with a term of zero
mass contributing zero. -/
theorem fourierEntropy_eq_sum {n : ℕ} (f : BoolCube n → Bool) :
    fourierEntropy f = ∑ S : Finset (Fin n),
      boolFourierCoeff n (cubeVal ∘ f) S ^ 2 *
        Real.logb 2 (1 / boolFourierCoeff n (cubeVal ∘ f) S ^ 2) := by
  rw [fourierEntropy, InformationTheory.shannonEntropy, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [spectralSample_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
  simp only [Real.negMulLog, Real.logb, one_div, Real.log_inv] <;> ring

end BooleanCube

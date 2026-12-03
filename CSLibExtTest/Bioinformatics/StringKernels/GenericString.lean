/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.StringKernels.GenericString
public meta import CSLibExt.Bioinformatics.StringKernels.GenericString

/-!
# Generic string kernel tests

Executed fixtures: the windows `x_{i+1..i+l}` of a string of length `4`, and the number of windows
of a string shorter than `l`. Closed checks: the coordinates of the concatenated encoding `ψ_l`;
the generic string kernel of the empty string, of two one-letter strings (also with `L = 3`, where
no window of length `2` or `3` exists), and of two two-letter strings with `L = 1`; the cost of the
incremental computation for strings of lengths `3` and `2` with `L = 2`; and, from the theorem,
the result and cost bound of that computation, the symmetry of the kernel, the nonnegativity of
its diagonal and the kernel ridge regression system for one training string.
-/

namespace Cslib.Bioinformatics.StringKernels.Tests

open Real Matrix Cslib.Algorithms.Lean
open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
open scoped RealInnerProductSpace

-- The windows of length `2` of `[10, 11, 12, 13]` start at positions `0, 1, 2`.
#guard List.ofFn (substringWindow [10, 11, 12, 13] 2 ⟨0, by decide⟩) = [10, 11]
#guard List.ofFn (substringWindow [10, 11, 12, 13] 2 ⟨2, by decide⟩) = [12, 13]
#guard ([10, 11, 12, 13] : List ℕ).length + 1 - 2 = 3
-- A string shorter than `l` has no window of length `l`.
#guard ([10] : List ℕ).length + 1 - 2 = 0

-- Coordinate `d k + p` of `ψ_l(y)` is coordinate `p` of `ψ(y_{k+1})`: with `d = 2`, coordinate
-- `3` of `ψ_2(y)` is coordinate `1` of `ψ(y_2)`.
example (ψ : ℕ → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℕ) :
    concatEncoding ψ 2 y 3 = ψ (y 1) 1 :=
  concatEncoding_apply ψ 2 y 1 1

variable {d : ℕ} (ψ : ℕ → EuclideanSpace ℝ (Fin d)) (σp σc : ℝ)

-- The empty string has no windows.
example (L : ℕ) (x' : List ℕ) : genericStringKernel ψ L σp σc [] x' = 0 := by
  simp [genericStringKernel_eq_sum_range]

-- Two one-letter strings: one pair of windows, at the same position, so the positional factor
-- is `1`; with `L = 3` the lengths `2` and `3` contribute nothing.
example (a b : ℕ) :
    genericStringKernel ψ 1 σp σc [a] [b] = exp (-‖ψ a - ψ b‖ ^ 2 / (2 * σc ^ 2)) := by
  simp [genericStringKernel, norm_concatEncoding_sub_sq, substringWindow]

example (a b : ℕ) :
    genericStringKernel ψ 3 σp σc [a] [b] = exp (-‖ψ a - ψ b‖ ^ 2 / (2 * σc ^ 2)) := by
  rw [genericStringKernel_eq_sum_range]
  simp [Finset.sum_range_succ]

-- Two two-letter strings with `L = 1`: four pairs of letters, two of them shifted by one.
example (a b a' b' : ℕ) :
    genericStringKernel ψ 1 σp σc [a, b] [a', b'] =
      exp (-‖ψ a - ψ a'‖ ^ 2 / (2 * σc ^ 2)) + exp (-‖ψ b - ψ b'‖ ^ 2 / (2 * σc ^ 2)) +
        exp (-1 / (2 * σp ^ 2)) *
          (exp (-‖ψ a - ψ b'‖ ^ 2 / (2 * σc ^ 2)) + exp (-‖ψ b - ψ a'‖ ^ 2 / (2 * σc ^ 2))) := by
  rw [genericStringKernel_eq_sum_range]
  simp [Finset.sum_range_succ]
  ring

-- The incremental computation for strings of lengths `3` and `2` with `L = 2` takes `8`
-- operations, one for each term of the triple sum (`3 · 2` for `l = 1`, `2 · 1` for `l = 2`),
-- within the bound `L |x| |x'| = 12`.
example (E : ℕ → ℕ → ℝ) :
    (genericStringKernelTimed E 2 σp σc [0, 1, 2] [0, 1]).time = 8 := by
  rw [genericStringKernelTimed_eq]
  simp [Finset.sum_range_succ]

variable {σp σc} (hσp : 0 < σp) (hσc : 0 < σc)
include hσp hσc

-- The theorem's item 7 for these strings: the computation returns the kernel, within `L |x| |x'|`
-- operations.
example (L : ℕ) :
    genericStringKernelTimed (fun a a' => ‖ψ a - ψ a'‖ ^ 2) L σp σc [0, 1, 2] [0, 1] =
        ⟨genericStringKernel ψ L σp σc [0, 1, 2] [0, 1],
          ∑ i ∈ Finset.range (3 + 1), ∑ j ∈ Finset.range (2 + 1), min L (min (3 - i) (2 - j))⟩ ∧
      ∑ i ∈ Finset.range (3 + 1), ∑ j ∈ Finset.range (2 + 1), min L (min (3 - i) (2 - j)) ≤
        L * 3 * 2 :=
  (isPosDefKernel_genericStringKernel ψ L hσp hσc).2.2.2.2.2.2 [0, 1, 2] [0, 1]

-- The kernel is symmetric on the strings of length at least `L`.
example (L : ℕ) (x x' : {x : List ℕ // L ≤ x.length}) :
    genericStringKernel ψ L σp σc x x' = genericStringKernel ψ L σp σc x' x := by
  obtain ⟨H, _, _, _, φ, hφ⟩ := (isPosDefKernel_genericStringKernel ψ L hσp hσc).2.2.1
  rw [hφ, hφ, real_inner_comm]

-- Its diagonal is nonnegative.
example (L : ℕ) (x : {x : List ℕ // L ≤ x.length}) : 0 ≤ genericStringKernel ψ L σp σc x x := by
  obtain ⟨H, _, _, _, φ, hφ⟩ := (isPosDefKernel_genericStringKernel ψ L hσp hσc).2.2.1
  rw [hφ]
  exact real_inner_self_nonneg

-- Kernel ridge regression with one training string `x` and target `e`: the system
-- `(GS(x, x) + 1/C) α = e` has the unique solution `α = (GS(x, x) + 1/C)⁻¹ e`.
example (L : ℕ) (x : {x : List ℕ // L ≤ x.length}) (e : Fin 1 → ℝ) {C : ℝ} (hC : 0 < C)
    (a : Fin 1 → ℝ) :
    (Cslib.MachineLearning.GaussianProcessRegression.kernelMatrix
        (fun x x' : {x : List ℕ // L ≤ x.length} => genericStringKernel ψ L σp σc x x')
        ![x] ![x] + C⁻¹ • 1) *ᵥ a = e ↔
      a = (Cslib.MachineLearning.GaussianProcessRegression.kernelMatrix
        (fun x x' : {x : List ℕ // L ≤ x.length} => genericStringKernel ψ L σp σc x x')
        ![x] ![x] + C⁻¹ • 1)⁻¹ *ᵥ e :=
  ((isPosDefKernel_genericStringKernel ψ L hσp hσc).2.2.2.1 1 ![x] e C hC).2 a

end Cslib.Bioinformatics.StringKernels.Tests

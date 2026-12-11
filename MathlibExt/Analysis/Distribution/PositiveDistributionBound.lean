/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Distribution.Distribution
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity

/-!
# Positive distributions are bounded by the supremum norm on compact sets

Let $T$ be a positive distribution and $K$ compact. Take a nonnegative test function $\varphi$ equal
to $1$ on $K$. If $f$ is supported in $K$ and $M=\sup_K|f|$, then $M\varphi\pm f\ge0$, so
positivity gives $|T(f)|\le T(\varphi)\,M$.
-/

public section

open TopologicalSpace
open scoped Distributions
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted

namespace PositiveDistributionBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Positive distributions are bounded by the supremum on a compact set.** Let $T$ be a
distribution on a finite-dimensional real normed space $E$ with $T(f)\ge0$ for every nonnegative
test function $f$, and let $K\subseteq E$ be compact. Then there is a constant $c\ge0$ such that
$|T(f)|\le c\,\sup_{x\in K}|f(x)|$ for every test function $f$ whose closed support lies in $K$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 26.5, p. 413, on $\mathbb R^n$, https://bass.math.uconn.edu/. The statement on a
finite-dimensional normed space and the proof are derived here. -/
theorem exists_abs_le_mul_sSup (T : 𝓓'((⊤ : Opens E), ℝ))
    (hT : ∀ f : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ f x) → 0 ≤ T f) {K : Set E}
    (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : 𝓓((⊤ : Opens E), ℝ), tsupport f ⊆ K →
      |T f| ≤ c * sSup ((fun x ↦ |f x|) '' K) := by
  obtain ⟨φ, hφ0, -, hφ1⟩ := testFunction_partitionOfUnity (ι := Unit) hK (U := fun _ ↦ ⊤)
    (fun x _ ↦ by simp)
  set ψ := φ ()
  have hψ1 : ∀ x ∈ K, ψ x = 1 := fun x hx ↦ by simpa using hφ1 x hx
  refine ⟨T ψ, hT ψ (hφ0 ()), fun f hf ↦ ?_⟩
  set M := sSup ((fun x ↦ |f x|) '' K)
  have hM0 : 0 ≤ M := Real.sSup_nonneg fun y ⟨x, _, hy⟩ ↦ hy ▸ abs_nonneg _
  have hbdd : BddAbove ((fun x ↦ |f x|) '' K) :=
    hK.bddAbove_image (TestFunction.contDiff f).continuous.abs.continuousOn
  have hfK : ∀ x ∈ K, |f x| ≤ M := fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
  have hf0 : ∀ x ∉ K, f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hf hx')
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ M * T ψ + s * T f := by
    intro s hs
    have h := hT (M • ψ + s • f) fun x ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul]
      by_cases hx : x ∈ K
      · rw [hψ1 x hx, mul_one]
        have := abs_le.mp (hfK x hx)
        rcases hs with rfl | rfl <;> linarith
      · rw [hf0 x hx, mul_zero, add_zero]
        exact mul_nonneg hM0 (hφ0 () x)
    simpa [map_add, map_smul, smul_eq_mul] using h
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

end PositiveDistributionBound

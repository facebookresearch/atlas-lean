/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Complex.Order
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity

/-!
# Positive distributions are bounded by the supremum norm on compact sets

Let $T$ be a positive distribution and $K$ compact. Take a nonnegative test function $\varphi$ equal
to $1$ on $K$. If $f$ is supported in $K$ and $M=\sup_K|f|$, then $M\varphi\pm f\ge0$, so
positivity gives $|T(f)|\le T(\varphi)\,M$. For a complex-linear positive functional on complex test
functions, the real and imaginary parts of $T$ restricted to real tests are real positive
distributions, and a complex test function splits into its real and imaginary parts.
-/

public section

open TopologicalSpace
open scoped Distributions ComplexOrder
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted

namespace PositiveDistributionBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Positive distributions are bounded by the supremum on a compact set.** Let $T$ be a
distribution on a finite-dimensional real normed space $E$ with $T(f)\ge0$ for every nonnegative
test function $f$, and let $K\subseteq E$ be compact. Then there is a constant $c\ge0$ such that
$|T(f)|\le c\,\sup_{x\in K}|f(x)|$ for every test function $f$ whose closed support lies in $K$.

Source: proved here, as the real-scalar step towards Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, Exercise 26.5, p. 413, https://bass.math.uconn.edu/, whose complex form is
`exists_norm_le_mul_sSup`. -/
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

/-- **Positive complex distributions are bounded by the supremum on a compact set.** Let $T$
be a complex-linear continuous functional on the complex test functions on a finite-dimensional
real normed space $E$, with $T(f)\ge0$ for every test function $f$ with values in $[0,\infty)$,
and let $K\subseteq E$ be compact. Then there is a constant $c\ge0$ such that
$|T(f)|\le c\,\sup_{x\in K}|f(x)|$ for every test function $f$ whose closed support lies in $K$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 26.5, p. 413, on $\mathbb R$, https://bass.math.uconn.edu/. The statement on a
finite-dimensional real normed space and the proof are derived here. -/
theorem exists_norm_le_mul_sSup (T : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ)
    (hT : ∀ f : 𝓓((⊤ : Opens E), ℂ), (∀ x, 0 ≤ f x) → 0 ≤ T f) {K : Set E}
    (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : 𝓓((⊤ : Opens E), ℂ), tsupport f ⊆ K →
      ‖T f‖ ≤ c * sSup ((fun x ↦ ‖f x‖) '' K) := by
  let J : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℂ) :=
    TestFunction.postcompCLM Complex.ofRealCLM
  let L := (T.restrictScalars ℝ).comp J
  let A := Complex.reCLM.comp L
  let B := Complex.imCLM.comp L
  have pos (g : 𝓓((⊤ : Opens E), ℝ)) (hg : ∀ x, 0 ≤ g x) : 0 ≤ T (J g) := by
    apply hT; intro x
    change 0 ≤ ((g x : ℝ) : ℂ); exact_mod_cast hg x
  obtain ⟨a, ha, hA⟩ := exists_abs_le_mul_sSup A
    (fun g hg ↦ (Complex.nonneg_iff.mp (pos g hg)).1) hK
  obtain ⟨b, hb, hB⟩ := exists_abs_le_mul_sSup B
    (fun g hg ↦ (Complex.nonneg_iff.mp (pos g hg)).2.le) hK
  have real_bound (g : 𝓓((⊤ : Opens E), ℝ)) (hg : tsupport g ⊆ K) :
      ‖T (J g)‖ ≤ (a + b) * sSup ((fun x ↦ |g x|) '' K) := by
    have hz := (Complex.norm_le_abs_re_add_abs_im (T (J g))).trans
      (add_le_add (hA g hg) (hB g hg))
    simpa only [add_mul] using hz
  refine ⟨2 * (a + b), by positivity, fun f hf ↦ ?_⟩
  set M := sSup ((fun x ↦ ‖f x‖) '' K)
  have hM : 0 ≤ M := Real.sSup_nonneg fun y ⟨x, _, hx⟩ ↦ hx ▸ norm_nonneg _
  have hbd : BddAbove ((fun x ↦ ‖f x‖) '' K) :=
    hK.bddAbove_image (TestFunction.contDiff f).continuous.norm.continuousOn
  have hfm (x) (hx : x ∈ K) : ‖f x‖ ≤ M := le_csSup hbd ⟨x, hx, rfl⟩
  have est (P : ℂ →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖) :
      ‖T (J (TestFunction.postcompCLM P f))‖ ≤ (a + b) * M := by
    let g : 𝓓((⊤ : Opens E), ℝ) := TestFunction.postcompCLM P f
    have hg : tsupport g ⊆ K := (tsupport_comp_subset (map_zero P) f).trans hf
    refine (real_bound g hg).trans (mul_le_mul_of_nonneg_left ?_ (add_nonneg ha hb))
    refine Real.sSup_le ?_ hM
    rintro _ ⟨x, hx, rfl⟩
    exact (hP _).trans (hfm x hx)
  let u : 𝓓((⊤ : Opens E), ℝ) := TestFunction.postcompCLM Complex.reCLM f
  let v : 𝓓((⊤ : Opens E), ℝ) := TestFunction.postcompCLM Complex.imCLM f
  have hu : ‖T (J u)‖ ≤ (a + b) * M := est _ Complex.abs_re_le_norm
  have hv : ‖T (J v)‖ ≤ (a + b) * M := est _ Complex.abs_im_le_norm
  have splitf : f = J u + Complex.I • J v := by
    ext x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  calc ‖T f‖ = ‖T (J u) + Complex.I • T (J v)‖ := by
        conv_lhs => rw [splitf, map_add, map_smul]
    _ ≤ ‖T (J u)‖ + ‖Complex.I • T (J v)‖ := norm_add_le _ _
    _ ≤ 2 * (a + b) * M := by rw [norm_smul, Complex.norm_I, one_mul]; linarith

end PositiveDistributionBound

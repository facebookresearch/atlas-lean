/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LyapunovStability
public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Decay certificates from the Perron root of an irreducible Metzler matrix

A real square matrix `W` is Metzler when its off-diagonal entries are nonnegative. When its
off-diagonal support is also strongly connected, `MathlibExt.LinearAlgebra.Matrix.MetzlerPerron`
gives a real `r` (the Perron root) and vectors with positive entries that are left and right
eigenvectors of `W` for `r`. This file shows that `r` is the largest real part of a complex
eigenvalue of `W`, also after the affine change `W ↦ c • W + d • 1` with `c ≥ 0`, and that a
nonnegative left eigenvector for an eigenvalue `r ≤ -α` is a linear Lyapunov function that decays at
rate `α`.

## Main results

* `IsSupportIrreducible.re_le_of_mem_spectrum`: every complex eigenvalue `μ` of `W` has `Re μ ≤ r`.
* `IsSupportIrreducible.forall_re_le_iff`: on a nonempty index type, all complex eigenvalues of `W`
  have real part at most `a` exactly when `r ≤ a`.
* `IsSupportIrreducible.re_le_of_mem_spectrum_smul_add`: for `c ≥ 0` and real `d`, every complex
  eigenvalue `μ` of `c • W + d • 1` has `Re μ ≤ c r + d`.
* `dotProduct_le_exp_mul_of_vecMul_eq_smul`: if `u` has nonnegative entries, `uᵀ W = r uᵀ` and
  `r ≤ -α`, then along a curve `x` with nonnegative entries and `u ⬝ x' ≤ u ⬝ (W x)` on `[t₀, ∞)`,
  `u ⬝ x(t) ≤ e^{-α (t - t₀)} (u ⬝ x(t₀))` for every `t ≥ t₀`.
-/

@[expose] public section

open Real Set
open scoped Matrix

namespace MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι]

-- A nonzero left eigenvector puts its eigenvalue in the complex spectrum.
private theorem mem_spectrum_of_vecMul_eq_smul [DecidableEq ι] {W : Matrix ι ι ℝ} {r : ℝ}
    {u : ι → ℝ} (hu : u ≠ 0) (huW : u ᵥ* W = r • u) :
    (r : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) := by
  have h := mem_spectrum_of_mulVec_eq_smul (W := Wᵀ) hu
    (by rw [Matrix.mulVec_transpose]; exact huW)
  rwa [Matrix.transpose_map, Matrix.spectrum_transpose] at h

/-- **The Perron root bounds every real part.** Let `W` be a real square matrix on a finite index
type whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly
connected, and let `u` be a vector with positive entries and `uᵀ W = r uᵀ`. Then every complex
eigenvalue `μ` of `W` (a point of the spectrum of its complexification) has `Re μ ≤ r`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Lemma 4.3. -/
theorem IsSupportIrreducible.re_le_of_mem_spectrum [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (huW : u ᵥ* W = r • u) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ))) : μ.re ≤ r := by
  by_cases h : μ = r
  · simp [h]
  · exact (hirr.re_lt_of_mem_spectrum hW hu huW hμ h).le

/-- **The Perron root is the largest real part of an eigenvalue.** Let `W` be a real square matrix
on a nonempty finite index type whose off-diagonal entries are nonnegative and whose off-diagonal
support is strongly connected, and let `u` be a vector with positive entries and `uᵀ W = r uᵀ`. Then
for every real `a`, all complex eigenvalues `μ` of `W` have `Re μ ≤ a` if and only if `r ≤ a`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Lemma 4.3 and Definition 4.4. -/
theorem IsSupportIrreducible.forall_re_le_iff [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ}
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (huW : u ᵥ* W = r • u) (a : ℝ) :
    (∀ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), μ.re ≤ a) ↔ r ≤ a := by
  constructor
  · intro h
    have hu0 : u ≠ 0 := fun h0 => (hu (Classical.arbitrary ι)).ne' (by simp [h0])
    simpa using h _ (mem_spectrum_of_vecMul_eq_smul hu0 huW)
  · intro h μ hμ
    exact (hirr.re_le_of_mem_spectrum hW hu huW hμ).trans h

/-- **The Perron bound after an affine change.** Let `W` be a real square matrix on a finite index
type whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly
connected, let `u` be a vector with positive entries and `uᵀ W = r uᵀ`, and let `c ≥ 0` and `d` be
real numbers. Then every complex eigenvalue `μ` of `c • W + d • 1` has `Re μ ≤ c r + d`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Lemma 4.3 and the shift by a
multiple of the identity in its proof. -/
theorem IsSupportIrreducible.re_le_of_mem_spectrum_smul_add [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (huW : u ᵥ* W = r • u) {c d : ℝ} (hc : 0 ≤ c) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((c • W + d • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ))) :
    μ.re ≤ c * r + d := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact absurd hμ (by simp [spectrum.of_subsingleton])
  have hu0 : u ≠ 0 := fun h0 => (hu (Classical.arbitrary ι)).ne' (by simp [h0])
  have hne : (spectrum ℂ (W.map (algebraMap ℝ ℂ))).Nonempty :=
    ⟨_, mem_spectrum_of_vecMul_eq_smul hu0 huW⟩
  have hmap : (c • W + d • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) =
      (c : ℂ) • W.map (algebraMap ℝ ℂ) + algebraMap ℂ (Matrix ι ι ℂ) (d : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.algebraMap_matrix_apply]
  rw [hmap, ← spectrum.add_singleton_eq, spectrum.smul_eq_smul _ _ hne] at hμ
  obtain ⟨_, ⟨ν, hν, rfl⟩, _, rfl, rfl⟩ := hμ
  have hνr := hirr.re_le_of_mem_spectrum hW hu huW hν
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith

/-- **Decay along a nonnegative left eigenvector.** Let `W` be a real square matrix on a finite
index type, let `u` be a vector with nonnegative entries and `uᵀ W = r uᵀ`, and let `r ≤ -α`. Let
`x` be a curve in `ℝ^ι` that has derivative `x' t` at every `t ≥ t₀`, has nonnegative entries at
every `t ≥ t₀`, and satisfies `u ⬝ x'(t) ≤ u ⬝ (W x(t))` for every `t ≥ t₀`. Then
`u ⬝ x(t) ≤ e^{-α (t - t₀)} (u ⬝ x(t₀))` for every `t ≥ t₀`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, proofs of Propositions 4.1 and
4.2. -/
theorem dotProduct_le_exp_mul_of_vecMul_eq_smul {W : Matrix ι ι ℝ} {u : ι → ℝ} {r α t₀ : ℝ}
    (hu : ∀ i, 0 ≤ u i) (huW : u ᵥ* W = r • u) (hr : r ≤ -α) {x x' : ℝ → ι → ℝ}
    (hx : ∀ t, t₀ ≤ t → HasDerivAt x (x' t) t) (hx0 : ∀ t, t₀ ≤ t → ∀ i, 0 ≤ x t i)
    (hle : ∀ t, t₀ ≤ t → u ⬝ᵥ x' t ≤ u ⬝ᵥ (W *ᵥ x t)) {t : ℝ} (ht : t₀ ≤ t) :
    u ⬝ᵥ x t ≤ exp (-(α * (t - t₀))) * u ⬝ᵥ x t₀ := by
  have hL : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => u ⬝ᵥ x (t₀ + s)) (u ⬝ᵥ x' (t₀ + s))
      (Ici 0) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => x (t₀ + s)) (x' (t₀ + s)) s :=
      (hx (t₀ + s) (by linarith)).comp_const_add t₀ s
    have h2 : HasDerivAt (fun s => u ⬝ᵥ x (t₀ + s)) (u ⬝ᵥ x' (t₀ + s)) s := by
      simp only [dotProduct]
      exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 h1 i).const_mul (u i)
    exact h2.hasDerivWithinAt
  have hb : ∀ s, 0 ≤ s → u ⬝ᵥ x' (t₀ + s) ≤ -α * u ⬝ᵥ x (t₀ + s) := by
    intro s hs
    have hxs := hx0 (t₀ + s) (by linarith)
    have hnn : 0 ≤ u ⬝ᵥ x (t₀ + s) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hxs i)
    calc u ⬝ᵥ x' (t₀ + s) ≤ u ⬝ᵥ (W *ᵥ x (t₀ + s)) := hle _ (by linarith)
      _ = r * u ⬝ᵥ x (t₀ + s) := by
        rw [Matrix.dotProduct_mulVec, huW, smul_dotProduct, smul_eq_mul]
      _ ≤ -α * u ⬝ᵥ x (t₀ + s) := mul_le_mul_of_nonneg_right hr hnn
  have h := le_exp_mul_of_hasDerivWithinAt_Ici hL hb (sub_nonneg.2 ht)
  simpa [neg_mul] using h

end MetaMathlibExt.Matrix

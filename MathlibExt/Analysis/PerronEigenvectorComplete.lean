/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Basic
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
public import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMonotone
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace WantedExt.Analysis.PerronEigenvectorWanted

open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted
open Filter Topology

section Helpers

/-- Any entrywise strictly positive matrix is irreducible. -/
private lemma isIrreducible_of_pos {n : Type*} {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) :
    A.IsIrreducible where
  nonneg i j := (hA i j).le
  connected i j := by
    let : Quiver n := Matrix.toQuiver A
    exact ⟨Quiver.Path.nil.cons (PLift.up (hA i j)), by simp⟩

/-- If `A.mulVec u = r • u` with `u ≠ 0`, then `(r : ℂ) ∈ spectrum ℂ (toComplexMatrix A)`. -/
private lemma mem_spectrum_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {u : n → ℝ} {r : ℝ} (hu : u ≠ 0) (hAu : A.mulVec u = r • u) :
    (r : ℂ) ∈ spectrum ℂ (toComplexMatrix A) := by
  rw [spectrum.mem_iff]
  intro hunit
  have hunit' : IsUnit ((r : ℂ) • (1 : Matrix n n ℂ) - toComplexMatrix A) := by
    rwa [Algebra.algebraMap_eq_smul_one] at hunit
  have hdet_ne : Matrix.det ((r : ℂ) • (1 : Matrix n n ℂ) - toComplexMatrix A) ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit').ne_zero
  let vc : n → ℂ := fun i => (u i : ℂ)
  have hvc_ne : vc ≠ 0 := by
    intro h0
    apply hu
    funext i
    exact Complex.ofReal_eq_zero.mp (congr_fun h0 i)
  have hmul : ((r : ℂ) • (1 : Matrix n n ℂ) - toComplexMatrix A).mulVec vc = 0 := by
    funext i
    have hi := congr_fun hAu i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hmap : (toComplexMatrix A).mulVec vc i = ((A.mulVec u i : ℝ) : ℂ) := by
      simp [toComplexMatrix, Matrix.mulVec, dotProduct, vc, Complex.ofReal_sum,
        Complex.ofReal_mul]
    rw [hmap, hi]
    simp [vc]
  exact hvc_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul)

/-- Every element of `spectrum ℂ (toComplexMatrix A)` is a root of the characteristic polynomial
`det (μ • 1 - toComplexMatrix A) = 0`. -/
private lemma det_eq_zero_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (toComplexMatrix A)) :
    Matrix.det (μ • (1 : Matrix n n ℂ) - toComplexMatrix A) = 0 := by
  by_contra hne
  rw [spectrum.mem_iff] at hμ
  apply hμ
  rw [Algebra.algebraMap_eq_smul_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)

/-- If every root `μ` of `det (μ • 1 - toComplexMatrix A) = 0` has `‖μ‖ ≤ r` (with `0 ≤ r`),
then `spectralRadius ℂ (toComplexMatrix A) ≤ ENNReal.ofReal r`. -/
private lemma spectralRadius_le_of_det_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ μ : ℂ, Matrix.det (μ • (1 : Matrix n n ℂ) - toComplexMatrix A) = 0 → ‖μ‖ ≤ r) :
    spectralRadius ℂ (toComplexMatrix A) ≤ ENNReal.ofReal r := by
  rw [spectralRadius]
  refine iSup₂_le fun μ hμ => ?_
  have hle : ‖μ‖ ≤ r := by
    rw [quasispectrum_eq_spectrum_union_zero] at hμ
    rcases hμ with hspec | rfl
    · exact hbound μ (det_eq_zero_of_mem_spectrum hspec)
    · simpa using hr
  calc (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ := by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hle

/-- The standard simplex `{u : n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}` is compact. -/
private lemma isCompact_simplex (n : Type*) [Fintype n] :
    IsCompact {u : n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1} := by
  have hsub : {u : n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1} ⊆
      Set.pi Set.univ (fun _ : n => Set.Icc (0 : ℝ) 1) := by
    intro u ⟨hnn, hsum⟩ i _
    refine ⟨hnn i, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hclosed : IsClosed {u : n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1} := by
    have h1 : IsClosed {u : n → ℝ | ∀ i, 0 ≤ u i} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {u : n → ℝ | ∑ i, u i = 1} := by
      have hcont : Continuous (fun u : n → ℝ => ∑ i : n, u i) := by
        classical
        induction (Finset.univ : Finset n) using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : n → ℝ => (0 : ℝ))
        | insert a s ha ih =>
          have hadd : Continuous (fun u : n → ℝ => u a + ∑ i ∈ s, u i) :=
            Continuous.add (continuous_apply a) ih
          simpa [Finset.sum_insert ha] using hadd
      exact isClosed_eq hcont continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

end Helpers

set_option linter.unusedDecidableInType false in
/-- **Perron eigenvector of a nonnegative matrix.** Let $B$ be a real square matrix with rows and
columns indexed by a nonempty finite set, with nonnegative entries (not necessarily irreducible).
Then the spectral radius of $B$ is an eigenvalue of $B$: there is a vector $u \ne 0$ with
nonnegative entries such that $B u = \rho(B) u$, where $\rho(B)$ is
`(spectralRadius ℂ (toComplexMatrix B)).toReal`, the spectral radius of the complexification of $B$,
expressed as a real number.

This is the weak form of the Perron–Frobenius theorem.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10,
Theorem 1.25 and the relaxed version for reducible matrices stated after it, as used in the proof
of Theorem 1.29. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
-/
theorem perron_eigenvector_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (B : Matrix n n ℝ) (hB : ∀ i j, 0 ≤ B i j) :
    ∃ u : n → ℝ, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧
      B.mulVec u = (spectralRadius ℂ (toComplexMatrix B)).toReal • u := by
  let J : Matrix n n ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  let Bp : ℕ → Matrix n n ℝ := fun k => B + ((1 : ℝ) / ((k : ℝ) + 1)) • J
  have hBp_pos : ∀ k i j, 0 < Bp k i j := fun k i j => by
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simp only [Bp, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    linarith [hB i j]
  have hBp_irred : ∀ k, (Bp k).IsIrreducible := fun k => isIrreducible_of_pos (hBp_pos k)
  -- Apply Perron–Frobenius to each strictly positive perturbation `Bp k`.
  have hpf : ∀ k, ∃ (r : ℝ) (u : n → ℝ),
      0 < r ∧ (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ (Bp k).mulVec u = r • u ∧
        ∀ μ : ℂ, Matrix.det (μ • (1 : Matrix n n ℂ) - toComplexMatrix (Bp k)) = 0 → ‖μ‖ ≤ r := by
    intro k
    obtain ⟨r, v, hr, hv, hmul, hmax⟩ := (hBp_irred k).perron_frobenius
    have hsum_pos : 0 < ∑ i : n, v i :=
      Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
    let u : n → ℝ := (∑ i, v i)⁻¹ • v
    refine ⟨r, u, hr, fun i => mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hv i).le, ?_, ?_, hmax⟩
    · simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hsum_pos.ne'
    · dsimp only [u]
      rw [Matrix.mulVec_smul, hmul, smul_comm]
  choose r u hr_pos hu_nn hu_sum hmul_eq hmax using hpf
  -- Identify `spectralRadius ℂ (toComplexMatrix (Bp k)) = ENNReal.ofReal (r k)`.
  have hspec_eq : ∀ k, spectralRadius ℂ (toComplexMatrix (Bp k)) = ENNReal.ofReal (r k) := by
    intro k
    apply le_antisymm (spectralRadius_le_of_det_bound (hr_pos k).le (hmax k))
    have hu_ne : u k ≠ 0 := by
      intro h0
      have h1 := hu_sum k
      simp [h0] at h1
    have hmem : (r k : ℂ) ∈ quasispectrum ℂ (toComplexMatrix (Bp k)) := by
      rw [quasispectrum_eq_spectrum_union_zero]
      exact Or.inl (mem_spectrum_of_mulVec_eq hu_ne (hmul_eq k))
    have hle : (‖(r k : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (toComplexMatrix (Bp k)) :=
      le_iSup₂_of_le (r k : ℂ) hmem le_rfl
    have heq : (‖(r k : ℂ)‖₊ : ENNReal) = ENNReal.ofReal (r k) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (hr_pos k).le]
    rwa [heq] at hle
  -- Monotonicity gives `spectralRadius(B) ≤ ENNReal.ofReal (r k) ≤ ENNReal.ofReal (r 0)`.
  have hspec_B_le : ∀ k, spectralRadius ℂ (toComplexMatrix B) ≤ ENNReal.ofReal (r k) := by
    intro k
    have hle_mat : ∀ i j, B i j ≤ Bp k i j := fun i j => by
      have hε : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      simp only [Bp, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      linarith
    have hmono := (Matrix.powers_le_and_spectralRadius_le_of_nonneg hB hle_mat).2
    change spectralRadius ℂ (toComplexMatrix B) ≤ spectralRadius ℂ (toComplexMatrix (Bp k)) at hmono
    rwa [hspec_eq k] at hmono
  have hspec_B_ne_top : spectralRadius ℂ (toComplexMatrix B) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hspec_B_le 0)
  have hr_ge_rho : ∀ k, (spectralRadius ℂ (toComplexMatrix B)).toReal ≤ r k := fun k => by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hspec_B_le k)
    rwa [ENNReal.toReal_ofReal (hr_pos k).le] at h1
  have hr_anti : Antitone r := by
    intro a b hab
    have hle_mat : ∀ i j, Bp b i j ≤ Bp a i j := fun i j => by
      simp only [Bp, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      have hden : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      linarith [one_div_le_one_div_of_le ha_pos hden]
    have hmono := (Matrix.powers_le_and_spectralRadius_le_of_nonneg (fun i j => (hBp_pos b i j).le)
      hle_mat).2
    change spectralRadius ℂ (toComplexMatrix (Bp b)) ≤
      spectralRadius ℂ (toComplexMatrix (Bp a)) at hmono
    rw [hspec_eq a, hspec_eq b] at hmono
    exact (ENNReal.ofReal_le_ofReal_iff (hr_pos a).le).mp hmono
  -- Since `r` is antitone and bounded below by `0`, it converges to some `rLim`.
  have hr_bdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hr_pos k).le⟩
  obtain ⟨rLim, hr_tend⟩ : ∃ rLim : ℝ, Tendsto r atTop (𝓝 rLim) :=
    ⟨⨅ k, r k, tendsto_atTop_ciInf hr_anti hr_bdd⟩
  -- Extract a convergent subsequence of `u` in the compact standard simplex.
  have hu_mem : ∀ k, u k ∈ {v : n → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} :=
    fun k => ⟨hu_nn k, hu_sum k⟩
  obtain ⟨uLim, ⟨huLim_nn, huLim_sum⟩, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_simplex n).isSeqCompact hu_mem
  have huLim_ne : uLim ≠ 0 := by
    intro h0
    simp [h0] at huLim_sum
  have hr_sub : Tendsto (r ∘ φ) atTop (𝓝 rLim) := hr_tend.comp hφ_mono.tendsto_atTop
  have hBp_entry : ∀ i j, Tendsto (fun k => Bp (φ k) i j) atTop (𝓝 (B i j)) := fun i j => by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    simpa [Bp, J] using tendsto_const_nhds.add h0
  -- Pass to the limit in `(Bp (φ k)).mulVec (u (φ k)) = r (φ k) • u (φ k)`.
  have hmul_lim : B.mulVec uLim = rLim • uLim := by
    have hL : Tendsto (fun k => (Bp (φ k)).mulVec (u (φ k))) atTop (𝓝 (B.mulVec uLim)) := by
      rw [tendsto_pi_nhds]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      classical
      induction (Finset.univ : Finset n) using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        simpa [Finset.sum_insert hj] using
          ((hBp_entry i j).mul (tendsto_pi_nhds.mp hu_tend j)).add ih
    have hR : Tendsto (fun k => r (φ k) • u (φ k)) atTop (𝓝 (rLim • uLim)) :=
      hr_sub.smul hu_tend
    have hEq : (fun k => (Bp (φ k)).mulVec (u (φ k))) = (fun k => r (φ k) • u (φ k)) :=
      funext fun k => hmul_eq (φ k)
    rw [hEq] at hL
    exact tendsto_nhds_unique hL hR
  -- Show `rLim = (spectralRadius ℂ (toComplexMatrix B)).toReal`.
  have hrLim_nn : 0 ≤ rLim := ge_of_tendsto' hr_sub fun k => (hr_pos (φ k)).le
  have hrLim_ge : (spectralRadius ℂ (toComplexMatrix B)).toReal ≤ rLim :=
    ge_of_tendsto' hr_sub fun k => hr_ge_rho (φ k)
  have hrLim_le : rLim ≤ (spectralRadius ℂ (toComplexMatrix B)).toReal := by
    have hmem : (rLim : ℂ) ∈ quasispectrum ℂ (toComplexMatrix B) := by
      rw [quasispectrum_eq_spectrum_union_zero]
      exact Or.inl (mem_spectrum_of_mulVec_eq huLim_ne hmul_lim)
    have hle : (‖(rLim : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (toComplexMatrix B) :=
      le_iSup₂_of_le (rLim : ℂ) hmem le_rfl
    have heq : (‖(rLim : ℂ)‖₊ : ENNReal) = ENNReal.ofReal rLim := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg hrLim_nn]
    rw [heq] at hle
    have h2 := ENNReal.toReal_mono hspec_B_ne_top hle
    rwa [ENNReal.toReal_ofReal hrLim_nn] at h2
  have hrLim_eq : rLim = (spectralRadius ℂ (toComplexMatrix B)).toReal :=
    le_antisymm hrLim_le hrLim_ge
  exact ⟨uLim, huLim_ne, huLim_nn, hrLim_eq ▸ hmul_lim⟩

end WantedExt.Analysis.PerronEigenvectorWanted

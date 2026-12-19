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
import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.PositivePerron
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMonotone
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Perron eigenvector of a nonnegative matrix

A real square matrix `B` with nonnegative entries, indexed by a nonempty finite type, has the
spectral radius of its complexification as an eigenvalue, with an eigenvector whose entries are
nonnegative. This is the weak form of the Perron–Frobenius theorem: `B` need not be irreducible.

## Main statements

* `WantedExt.Analysis.PerronEigenvectorWanted.perron_eigenvector_nonneg`

## Implementation notes

The proof applies `Matrix.IsIrreducible.perron_frobenius` to the entrywise positive matrices
`B + (1 / (k + 1)) • J`, where `J` is the all-ones matrix. It normalizes their Perron vectors
to the standard simplex and passes to the limit along a convergent subsequence. Monotonicity
of the spectral radius (`Matrix.powers_le_and_spectralRadius_le_of_nonneg`) identifies the
limit of the Perron roots with the spectral radius of `B`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10,
  Theorem 1.25 and the relaxed version for reducible matrices stated after it.
-/

@[expose] public section

namespace WantedExt.Analysis.PerronEigenvectorWanted

open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted
open Filter Topology

section Helpers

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
  have hBp_irred : ∀ k, (Bp k).IsIrreducible := fun k =>
    MetaMathlibExt.Matrix.isIrreducible_of_pos (hBp_pos k)
  -- Apply Perron–Frobenius to each strictly positive perturbation `Bp k`.
  have hpf : ∀ k, ∃ (r : ℝ) (u : n → ℝ),
      0 < r ∧ (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ (Bp k).mulVec u = r • u ∧
        spectralRadius ℂ (toComplexMatrix (Bp k)) = ENNReal.ofReal r := by
    intro k
    obtain ⟨r, v, hr, hv, hmul, hmax⟩ := (hBp_irred k).perron_frobenius
    have hspec : spectralRadius ℂ (toComplexMatrix (Bp k)) = ENNReal.ofReal r :=
      Matrix.spectralRadius_eq_of_perron (fun i j => (hBp_pos k i j).le) hr hv hmul hmax
    have hsum_pos : 0 < ∑ i : n, v i :=
      Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
    let u : n → ℝ := (∑ i, v i)⁻¹ • v
    refine ⟨r, u, hr, fun i => mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hv i).le, ?_, ?_, hspec⟩
    · simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hsum_pos.ne'
    · dsimp only [u]
      rw [Matrix.mulVec_smul, hmul, smul_comm]
  choose r u hr_pos hu_nn hu_sum hmul_eq hspec_eq using hpf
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
    have hle : ENNReal.ofReal rLim ≤ spectralRadius ℂ (toComplexMatrix B) :=
      Matrix.le_spectralRadius_of_smul_le_mulVec hB huLim_nn huLim_ne hrLim_nn hmul_lim.ge
    have h2 := ENNReal.toReal_mono hspec_B_ne_top hle
    rwa [ENNReal.toReal_ofReal hrLim_nn] at h2
  have hrLim_eq : rLim = (spectralRadius ℂ (toComplexMatrix B)).toReal :=
    le_antisymm hrLim_le hrLim_ge
  exact ⟨uLim, huLim_ne, huLim_nn, hrLim_eq ▸ hmul_lim⟩

end WantedExt.Analysis.PerronEigenvectorWanted

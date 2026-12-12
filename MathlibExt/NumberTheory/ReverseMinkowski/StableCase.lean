/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import MathlibExt.NumberTheory.ReverseMinkowski.Voronoi
import MathlibExt.NumberTheory.ReverseMinkowski.VoronoiGradient
import MathlibExt.NumberTheory.ReverseMinkowski.Sublattice
import MathlibExt.NumberTheory.ReverseMinkowski.DetFinite
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeDet
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeMass
import MathlibExt.NumberTheory.ReverseMinkowski.Stability
import MathlibExt.NumberTheory.ReverseMinkowski.Extremal
import MathlibExt.Probability.GaussianConvexDilation
import MathlibExt.Analysis.Convex.GaussianIsotropicPosition
import MathlibExt.Analysis.Convex.GaussianGoodPosition

/-!
# The reverse Minkowski theorem, conditional on the `ℓℓ*` estimate

This file assembles the proof of the reverse Minkowski theorem of Regev and Stephens-Davidowitz
from its ingredients, taking the `ℓℓ*` estimate (Theorem 4.8 of the paper) as the hypothesis
`EllEllStarEstimate`.

* `gaussMass_voronoiCell_ge_of_isStable`: for a stable full-rank lattice `L` of an
  `n`-dimensional space, the Voronoi cell of `L` has Gaussian measure at least `2/3` at the
  parameter `1 / (10 (log n + 2))` (Proposition 4.14 in its Voronoi form). The proof is by
  strong induction on `n`: a stable lattice minimizing the Voronoi mass either is a local
  minimum among determinant-one lattices, so that its Voronoi cell is in isotropic Gaussian
  position and Bobkov's theorem and the good position bound apply, or splits along a primitive
  sublattice of determinant one, where the two smaller Voronoi cells are handled by induction and
  the Gaussian dilation bound.
* `latticeMass_le_three_halves`: the reverse Minkowski bound
  `ρ_{1/t}(L) ≤ 3/2`, `t = 10 (log n + 2)`, for every full-rank lattice `L` all of whose
  sublattices have determinant at least one.

In the boundary case the paper uses the Gaussian isoperimetric inequality (Lemma 4.11) and a
numerical claim (Claim 4.13); here the dilation bound `1 - e^{-r τ} / 3` of
`MathlibExt.GaussianMeasure.gaussMass_dilate_ge` suffices, because the two deficits are at most
`(d/n)⁵/3` and `((n-d)/n)⁵/3`.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024.
-/

@[expose] public section

open Module Real Filter Topology MeasureTheory Submodule

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

/-- **The `ℓℓ*` estimate** (Theorem 4.8 of Regev and Stephens-Davidowitz, after Figiel and
Tomczak-Jaegermann, Lewis and Pisier), as a proposition: every compact convex origin-symmetric
body `K` with `0` in its interior, in a real inner product space `E` of dimension `n ≥ 1`, has a
determinant-one linear image with `ℓ_K(A) ℓ_{K°}((Aᵀ)⁻¹) ≤ n (log₂ n + 2) / π`. -/
def EllEllStarEstimate : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Set E), Convex ℝ K → IsCompact K →
    (∀ x ∈ K, -x ∈ K) → (0 : E) ∈ interior K → 1 ≤ finrank ℝ E →
    ∃ A : E ≃L[ℝ] E, LinearMap.det (A : E →ₗ[ℝ] E) = 1 ∧
      ellNorm K A * ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) ≤
        finrank ℝ E * (Real.logb 2 (finrank ℝ E) + 2) / π

/-- The parameter `10 (log n + 2)` is positive. -/
theorem revMinkParam_pos (n : ℕ) : 0 < revMinkParam n := by
  unfold revMinkParam
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  positivity

/-- The parameter `10 (log n + 2)` is monotone in `n ≥ 1`. -/
theorem revMinkParam_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : revMinkParam m ≤ revMinkParam n := by
  unfold revMinkParam
  have : Real.log m ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)
  linarith

/-- **The boundary case numerics.** For `0 < d < n`, if `a` and `b` exceed `1` minus a third of
`exp (-(1/2)(t_n - t_d))` and of `exp (-(1/2)(t_n - t_{n-d}))`, with `t_k = 10 (log k + 2)`,
then `a b ≥ 2/3`. -/
theorem two_thirds_le_mul_of_boundary {n d : ℕ} (hd : 0 < d) (hdn : d < n) {a b : ℝ}
    (ha : 1 - Real.exp (-(1 / 2 * (revMinkParam n - revMinkParam d))) / 3 ≤ a)
    (hb : 1 - Real.exp (-(1 / 2 * (revMinkParam n - revMinkParam (n - d)))) / 3 ≤ b) :
    2 / 3 ≤ a * b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.trans hdn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hnd : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdn
  have hsum : (d : ℝ) + ((n - d : ℕ) : ℝ) = n := by
    rw [Nat.cast_sub hdn.le]; ring
  have key : ∀ k : ℝ, 0 < k → k ≤ n →
      Real.exp (-(1 / 2 * (10 * (Real.log n + 2) - 10 * (Real.log k + 2)))) ≤ k / n := by
    intro k hk hkn
    have hl : Real.log k ≤ Real.log n := Real.log_le_log hk hkn
    have h1 : Real.log (k / n) = Real.log k - Real.log n := Real.log_div hk.ne' hn.ne'
    calc Real.exp (-(1 / 2 * (10 * (Real.log n + 2) - 10 * (Real.log k + 2))))
        ≤ Real.exp (Real.log (k / n)) := by
          apply Real.exp_le_exp.mpr
          rw [h1]; nlinarith
      _ = k / n := Real.exp_log (div_pos hk hn)
  have ea := key d hd' (by exact_mod_cast hdn.le)
  have eb := key ((n - d : ℕ) : ℝ) hnd (by rw [Nat.cast_sub hdn.le]; linarith)
  simp only [revMinkParam] at ha hb
  have hfrac : (d : ℝ) / n + ((n - d : ℕ) : ℝ) / n = 1 := by
    rw [← add_div, hsum, div_self hn.ne']
  have ha0 : 0 ≤ Real.exp (-(1 / 2 * (10 * (Real.log n + 2) - 10 * (Real.log d + 2)))) :=
    (Real.exp_pos _).le
  have hb0 : 0 ≤ Real.exp (-(1 / 2 * (10 * (Real.log n + 2) -
      10 * (Real.log ((n - d : ℕ) : ℝ) + 2)))) := (Real.exp_pos _).le
  nlinarith

/-- In a zero-dimensional space, every Voronoi cell is the whole space. -/
theorem voronoiCell_eq_univ_of_finrank_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h : finrank ℝ E = 0)
    (L : Submodule ℤ E) : voronoiCell L = Set.univ := by
  have : Subsingleton E := Module.finrank_zero_iff.mp h
  ext x
  simp only [voronoiCell, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro y _
  simp [Subsingleton.elim y 0]

/-- **Voronoi mass of stable lattices** (Proposition 4.14 of Regev and Stephens-Davidowitz, in its
Voronoi-cell form), assuming the `ℓℓ*` estimate. For a stable full-rank lattice `L` of an
`n`-dimensional real inner product space, the Voronoi cell of `L` has Gaussian measure at least
`2/3` at the parameter `1 / (10 (log n + 2))`. -/
theorem gaussMass_voronoiCell_ge_of_isStable (hll : EllEllStarEstimate) :
    ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], finrank ℝ E = n →
      ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], IsStable L →
        2 / 3 ≤ gaussMass (1 / revMinkParam n) (voronoiCell L) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ _ _ hE L _ _ hL
  have hs : 0 < 1 / revMinkParam n := one_div_pos.mpr (revMinkParam_pos n)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [voronoiCell_eq_univ_of_finrank_eq_zero hE, MathlibExt.GaussianMeasure.gaussMass_univ hs]
    norm_num
  have hn1 : 1 ≤ finrank ℝ E := hE ▸ hpos
  obtain ⟨Ls, _, _, hLs, hmin, hcase⟩ := exists_isStable_gaussMass_voronoiCell_min hs hn1
  refine le_trans ?_ (hmin L hL)
  have hball : Metric.closedBall (0 : E) (1 / 2) ⊆ voronoiCell Ls :=
    closedBall_subset_voronoiCell fun _ hy h0 ↦ one_le_norm_of_isStable hLs hy h0
  have hsymm : ∀ x ∈ voronoiCell Ls, -x ∈ voronoiCell Ls := fun _ hx ↦ neg_mem_voronoiCell hx
  rcases hcase with hloc | ⟨L', hp, hd0, hdn, hdet⟩
  · -- interior case: a local minimum is in isotropic Gaussian position
    have hiso := isGaussIsotropic_of_isLocalMin Ls _ hs hloc
    have hint : (0 : E) ∈ interior (voronoiCell Ls) := by
      have hb : Metric.ball (0 : E) (1 / 2) ⊆ voronoiCell Ls :=
        Metric.ball_subset_closedBall.trans hball
      exact interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
    have hvol : volume (voronoiCell Ls) = 1 := by
      rw [volume_voronoiCell, ← latticeDet_eq_covolume, hLs.1, ENNReal.ofReal_one]
    obtain ⟨A, hA, hge⟩ := MathlibExt.ConvexBody.exists_position_gaussMass_ge _
      (convex_voronoiCell Ls) (isCompact_voronoiCell Ls) hsymm hint hvol hn1
      (hll E _ (convex_voronoiCell Ls) (isCompact_voronoiCell Ls) hsymm hint hn1)
    rw [hE] at hge
    exact hge.trans (gaussMass_image_le_of_isGaussIsotropic _ (convex_voronoiCell Ls)
      (isCompact_voronoiCell Ls) hsymm ⟨0, hint⟩ hs hiso A hA)
  · -- boundary case: split along a primitive sublattice of determinant one
    set W := span ℝ (L' : Set E) with hW
    have hL'd : DiscreteTopology L' := discreteTopology_of_le hp.1
    set L₁ := L'.comap (W.subtype.restrictScalars ℤ) with hL₁
    set L₂ := (quotLattice Ls L').comap (Wᗮ.subtype.restrictScalars ℤ) with hL₂
    have : DiscreteTopology L₁ := discreteTopology_comap_subtype _ L'
    have : IsZLattice ℝ L₁ := isZLattice_comap_span L'
    have : DiscreteTopology (quotLattice Ls L') := discreteTopology_quotLattice hp
    have : DiscreteTopology L₂ := discreteTopology_comap_subtype _ _
    have : IsZLattice ℝ L₂ := isZLattice_comap_quotLattice hp
    have hst₁ : IsStable L₁ := IsStable.comap_span hLs hp.1 hdet
    have hst₂ : IsStable L₂ := IsStable.comap_quotLattice hLs hp hdet
    have hdimW : finrank ℝ W = finrank ℤ L' := (finrank_eq_finrank_span L').symm
    have hdimWp : finrank ℝ Wᗮ = n - finrank ℤ L' := by
      have := Submodule.finrank_add_finrank_orthogonal W
      omega
    set d := finrank ℤ L' with hd
    have hdn' : d < n := hE ▸ hdn
    have h₁ := ih d hdn' W hdimW L₁ hst₁
    have h₂ := ih (n - d) (by omega) Wᗮ hdimWp L₂ hst₂
    have hb₁ : Metric.closedBall (0 : W) (1 / 2) ⊆ voronoiCell L₁ :=
      closedBall_subset_voronoiCell fun _ hy h0 ↦ one_le_norm_of_isStable hst₁ hy h0
    have hb₂ : Metric.closedBall (0 : Wᗮ) (1 / 2) ⊆ voronoiCell L₂ :=
      closedBall_subset_voronoiCell fun _ hy h0 ↦ one_le_norm_of_isStable hst₂ hy h0
    have g₁ := MathlibExt.GaussianMeasure.gaussMass_dilate_ge (voronoiCell L₁)
      (convex_voronoiCell L₁) (isClosed_voronoiCell L₁) (by norm_num : (0 : ℝ) < 1 / 2) hb₁
      (revMinkParam_pos d) (sub_nonneg.mpr (revMinkParam_le hd0 hdn'.le)) h₁
    have g₂ := MathlibExt.GaussianMeasure.gaussMass_dilate_ge (voronoiCell L₂)
      (convex_voronoiCell L₂) (isClosed_voronoiCell L₂) (by norm_num : (0 : ℝ) < 1 / 2) hb₂
      (revMinkParam_pos (n - d))
      (sub_nonneg.mpr (revMinkParam_le (Nat.sub_pos_of_lt hdn') (Nat.sub_le n d))) h₂
    rw [add_sub_cancel] at g₁ g₂
    exact (two_thirds_le_mul_of_boundary hd0 hdn' g₁ g₂).trans
      (gaussMass_voronoiCell_mul_le Ls L' hp hs)

/-- **Reverse Minkowski bound** (Theorem 1.2 of Regev and Stephens-Davidowitz), assuming the
`ℓℓ*` estimate. Let `L` be a full-rank lattice of an `n`-dimensional real inner product space
such that every sublattice of `L` has determinant at least one, and `t = 10 (log n + 2)`. Then
`ρ_{1/t}(L) = ∑_{y ∈ L} exp (-π t² ‖y‖²) ≤ 3/2`. -/
theorem latticeMass_le_three_halves (hll : EllEllStarEstimate) (n : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hE : finrank ℝ E = n) (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h : ∀ L' : Submodule ℤ E, L' ≤ L → 1 ≤ latticeDet L') :
    latticeMass (1 / revMinkParam n) L ≤ 3 / 2 := by
  have hs : 0 < 1 / revMinkParam n := one_div_pos.mpr (revMinkParam_pos n)
  obtain ⟨M, _, _, hM, hLM⟩ := exists_isStable_latticeMass_le L h hs
  have hg := gaussMass_voronoiCell_ge_of_isStable hll n E hE M hM
  have hc := latticeMass_mul_gaussMass_voronoiCell_le M hs
  have hm : 0 ≤ latticeMass (1 / revMinkParam n) M :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  refine hLM.trans ?_
  nlinarith

end MathlibExt.GeometryOfNumbers

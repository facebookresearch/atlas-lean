/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan

Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted from
`SpherePacking/CohnElkies/LPBound.lean` of `thefundamentaltheor3m/Sphere-Packing-Lean` at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changes made: ported to Lean 4.36 and Mathlib
v4.36.0; stated for the packings and the sphere-packing constant
`MathlibExt.Geometry.euclideanPackingDensity` of
`MathlibExt.Geometry.Spherical.EuclideanPackingDensity`; moved the declarations into the
`MathlibExt.Geometry.SpherePacking` namespace, renamed several of them, and made the auxiliary
declarations private to this file; stated the bound for one periodic packing,
`upperDensity_le_cohnElkies`, without a fundamental domain or a nonempty center set.
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relator
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.RCLike.Inner
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Separation.CompletelyRegular
public import MathlibExt.Geometry.SpherePacking.Periodic
public import MathlibExt.Geometry.SpherePacking.PoissonLattice
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Combinatorics.Pigeonhole

/-!
# The Cohn–Elkies linear programming bound

For `d ≥ 1`, let `f : ℝ^d → ℂ` be a nonzero Schwartz function such that `f` and its Fourier
transform `𝓕 f` are real-valued, `f x ≤ 0` whenever `‖x‖ ≥ 1`, and `𝓕 f ≥ 0`. Then the
sphere-packing constant satisfies
`euclideanPackingDensity d ≤ f 0 / 𝓕 f 0 · vol(ball 0 (1 / 2))`
(`MathlibExt.Geometry.SpherePacking.euclideanPackingDensity_le_cohnElkies`).

The proof first shows that periodic packings are dense among all packings
(`periodicPackingDensity_eq_euclideanPackingDensity`), by periodizing the part of a packing in a
large cube, and then bounds the density of a periodic packing of separation one with Poisson
summation over its lattice (`upperDensity_le_cohnElkies`).

## References

* H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. (2) 157 (2003),
  no. 2, 689–714, Theorem 3.1.
* `thefundamentaltheor3m/Sphere-Packing-Lean`, `SpherePacking/CohnElkies/LPBound.lean`.
-/

namespace MathlibExt.Geometry.SpherePacking

section PeriodicPackingBoundaryControl

open scoped ENNReal Pointwise Topology BigOperators
open EuclideanSpace MeasureTheory Metric ZSpan Bornology Module Filter

variable {d : ℕ}

/-- Any coordinate of a vector is bounded in absolute value by the Euclidean norm. -/
lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by
    have hsq : (x.ofLp i) ^ 2 = ‖x.ofLp i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    exact Finset.single_le_sum (f := fun j : Fin d => ‖x.ofLp j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- If `ball x r ⊆ A` and `ball y r ⊆ B` with `A` and `B` disjoint, then `2 * r ≤ dist x y`. -/
lemma dist_le_of_disjoint_ball_subsets {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hx : ball x r ⊆ A) (hy : ball y r ⊆ B) (hAB : Disjoint A B) : 2 * r ≤ dist x y := by
  by_contra hlt
  refine Set.disjoint_left.1 hAB (hx (a := midpoint ℝ x y) ?_) (hy (a := midpoint ℝ x y) ?_) <;>
    simpa [Metric.mem_ball, dist_comm] using
      (by nlinarith [lt_of_not_ge hlt] : (1 / 2 : ℝ) * dist x y < r)

/-- The union of all lattice translates of a set `F` of representatives. -/
noncomputable def periodizedCenters (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) := ⋃ g : Λ, g +ᵥ F

/-- Membership in `periodizedCenters` is equivalent to being a translate of a point in `F`. -/
lemma mem_periodizedCenters_iff {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {F : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ periodizedCenters (d := d) Λ F ↔ ∃ g : Λ, ∃ f ∈ F, x = g +ᵥ f := by
  simp [periodizedCenters, Set.mem_vadd_set, eq_comm]

/-- `periodizedCenters` is closed under addition by lattice vectors. -/
lemma periodizedCenters_lattice_action {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {F : Set (EuclideanSpace ℝ (Fin d))} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Λ) (hy : y ∈ periodizedCenters (d := d) Λ F) :
    x + y ∈ periodizedCenters (d := d) Λ F := by
  rcases mem_periodizedCenters_iff.1 hy with ⟨g, f, hf, rfl⟩
  exact mem_periodizedCenters_iff.2
    ⟨⟨x, hx⟩ + g, f, hf, by simp [Submodule.vadd_def, vadd_eq_add, add_assoc]⟩

/-- Translating a ball by a lattice vector stays inside the translate of the ambient set. -/
lemma ball_vadd_subset_vadd {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {D : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} {g : Λ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ball x r ⊆ D) : ball (g +ᵥ x) r ⊆ g +ᵥ D := fun y hy =>
  ⟨(- (g : EuclideanSpace ℝ (Fin d))) +ᵥ y, hx <| by
    simpa [Metric.mem_ball, dist_eq_norm, Submodule.vadd_def, vadd_eq_add, sub_eq_add_neg,
      add_assoc, add_comm, add_left_comm] using hy, by simp [vadd_eq_add]⟩

/-- Construct a periodic sphere packing by translating a set of representatives `F ⊆ S.centers`
along a lattice `Λ`. -/
noncomputable def periodize_to_periodicSpherePacking
    (S : EuclideanPacking d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (D F : Set (EuclideanSpace ℝ (Fin d)))
    (hD_unique_covers : ∀ x, ∃! g : Λ, g +ᵥ x ∈ D) (hF_centers : F ⊆ S.centers)
    (hF_ball : ∀ x ∈ F, ball x (S.separation / 2) ⊆ D) : PeriodicPacking d where
  centers := periodizedCenters (d := d) Λ F
  separation := S.separation
  separation_pos := S.separation_pos
  separated := fun a ha' b hb' hab => by
    change S.separation ≤ dist a b
    rcases mem_periodizedCenters_iff.1 ha' with ⟨ga, fa, hfa, ha⟩
    rcases mem_periodizedCenters_iff.1 hb' with ⟨gb, fb, hfb, hb⟩
    by_cases hgg : ga = gb
    · subst hgg
      simpa [ha, hb] using (dist_vadd_cancel_left (ga : EuclideanSpace ℝ (Fin d)) fa fb).symm ▸
        S.separated (hF_centers hfa) (hF_centers hfb)
          (fun h => hab <| by simp [ha, hb, h])
    · simpa [ha, hb, two_mul, add_halves] using dist_le_of_disjoint_ball_subsets
        (ball_vadd_subset_vadd (hF_ball fa hfa)) (ball_vadd_subset_vadd (hF_ball fb hfb))
        (disjoint_vadd_of_unique_covers (D := D) hD_unique_covers hgg)
  lattice := Λ
  lattice_action := fun _ _ ↦ periodizedCenters_lattice_action
  lattice_discrete := inferInstance
  lattice_isZLattice := inferInstance

/-- The coordinate cube `[0,L)^d` as a set in `EuclideanSpace`. -/
def coordCube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) L}

/-- The "inner cube" `[r, L-r]^d` (closed intervals) used to keep radius-`r` balls inside
`coordCube L`. -/
def coordCubeInner (d : ℕ) (L r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc r (L - r)}

/-- A scaled basis used to realize `coordCube L` as a fundamental domain. -/
noncomputable def cubeBasis (d : ℕ) (L : ℝ) (hL : 0 < L) :
    Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis).isUnitSMul
    (fun _ : Fin d ↦ IsUnit.mk0 L (ne_of_gt hL))

/-- The lattice generated by `cubeBasis L hL`. -/
noncomputable def cubeLattice (d : ℕ) (L : ℝ) (hL : 0 < L) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (cubeBasis d L hL))

instance instDiscreteTopology_cubeLattice (L : ℝ) (hL : 0 < L) :
    DiscreteTopology (cubeLattice d L hL) := by
  change DiscreteTopology (Submodule.span ℤ (Set.range (cubeBasis d L hL)))
  infer_instance

instance instIsZLattice_cubeLattice (L : ℝ) (hL : 0 < L) :
    IsZLattice ℝ (cubeLattice d L hL) := by dsimp [cubeLattice]; infer_instance

lemma fundamentalDomain_cubeBasis_eq_coordCube (L : ℝ) (hL : 0 < L) :
    fundamentalDomain (cubeBasis d L hL) = coordCube d L := by
  ext x
  simp only [ZSpan.mem_fundamentalDomain, coordCube, cubeBasis, Module.Basis.repr_isUnitSMul,
    Units.smul_def, Units.val_inv_eq_inv_val, Set.mem_ofPred_eq, Set.mem_Ico]
  refine ⟨fun hx i => ?_, fun hx i => ?_⟩ <;> specialize hx i
  · exact ⟨by simpa [mul_inv_cancel₀ hL.ne'] using
        (by simpa [mul_assoc] using mul_nonneg hL.le hx.1 : 0 ≤ (L * L⁻¹) * x.ofLp i),
      by simpa [mul_inv_cancel₀ hL.ne'] using
        (by simpa [mul_assoc] using mul_lt_mul_of_pos_left hx.2 hL :
          (L * L⁻¹) * x.ofLp i < (L : ℝ) * 1)⟩
  · exact ⟨mul_nonneg (inv_pos.mpr hL).le hx.1, by
      simpa [mul_assoc, inv_mul_cancel₀ hL.ne'] using
        mul_lt_mul_of_pos_left hx.2 (inv_pos.mpr hL)⟩

lemma ball_subset_coordCube_of_mem_inner {L r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ coordCubeInner d L r) : ball x r ⊆ coordCube d L := fun y hy i => by
  have hsub := abs_lt.mp <| lt_of_le_of_lt (by simpa using abs_coord_le_norm (d := d) (y - x) i :
    |y i - x i| ≤ ‖y - x‖)
    (by simpa [Metric.mem_ball, dist_eq_norm, dist_comm] using hy : ‖y - x‖ < r)
  refine ⟨?_, ?_⟩ <;> linarith [(hx i).1, (hx i).2, hsub.1, hsub.2]

lemma periodizedCenters_inter_eq_of_subset {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {D F : Set (EuclideanSpace ℝ (Fin d))}
    (hF_sub : F ⊆ D) (hD_unique_covers : ∀ x, ∃! g : Λ, g +ᵥ x ∈ D) :
    periodizedCenters (d := d) Λ F ∩ D = F := by
  ext x
  have zvadd : ∀ y : EuclideanSpace ℝ (Fin d), (0 : ↥Λ) +ᵥ y = y := fun y => zero_vadd _ _
  refine ⟨?_, fun hxF => ⟨mem_periodizedCenters_iff.2 ⟨0, x, hxF, (zvadd x).symm⟩, hF_sub hxF⟩⟩
  rintro ⟨⟨_, ⟨g, rfl⟩, ⟨f, hfF, rfl⟩⟩, hxD⟩
  obtain ⟨_, _, hg0uniq⟩ := hD_unique_covers f
  have hg0g : g = 0 := by
    have h1 : (fun g ↦ g +ᵥ f ∈ D) g := hxD
    have h2 : (fun g ↦ g +ᵥ f ∈ D) (0 : ↥Λ) := by
      change (0 : ↥Λ) +ᵥ f ∈ D
      rw [zvadd]; exact hF_sub hfF
    exact (hg0uniq g h1).trans (hg0uniq 0 h2).symm
  rw [hg0g]
  change (0 : ↥Λ) +ᵥ f ∈ F
  rw [zvadd]
  exact hfF

namespace PeriodicConstant

private lemma volume_preimage_ofLp (s : Set (Fin d → ℝ)) (hs : MeasurableSet s) :
    volume ((fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹' s) = volume s := by
  simpa using (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage hs.nullMeasurableSet

lemma coordCube_unique_covers (L : ℝ) (hL : 0 < L) :
    ∀ x, ∃! g : cubeLattice d L hL, g +ᵥ x ∈ coordCube d L := fun x => by
  have h := exist_unique_vadd_mem_fundamentalDomain (cubeBasis d L hL) x
  rw [fundamentalDomain_cubeBasis_eq_coordCube L hL] at h
  exact h

lemma isBounded_coordCube (L : ℝ) (hL : 0 < L) : IsBounded (coordCube d L) := by
  simpa [fundamentalDomain_cubeBasis_eq_coordCube L hL] using
    fundamentalDomain_isBounded (cubeBasis d L hL)

lemma volume_coordCube (L : ℝ) : volume (coordCube d L) = (ENNReal.ofReal L) ^ d := by
  rw [show coordCube d L = (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹'
        (Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) L) from
      Set.ext fun x => by simp [coordCube, Set.mem_pi],
    volume_preimage_ofLp _
      (.pi Set.countable_univ fun _ _ ↦ measurableSet_Ico), volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico, sub_zero]

lemma coordCubeInner_eq_preimage_ofLp (L r : ℝ) :
    coordCubeInner d L r =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹'
        (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc r (L - r)) := by
  ext x; simp [coordCubeInner, Pi.le_def, forall_and]

lemma volume_coordCubeInner (L r : ℝ) :
    volume (coordCubeInner d L r) = (ENNReal.ofReal (L - 2 * r)) ^ d := by
  rw [coordCubeInner_eq_preimage_ofLp, volume_preimage_ofLp _
    (.pi Set.countable_univ fun _ _ ↦ measurableSet_Icc), volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc, sub_eq_add_neg, add_left_comm, add_comm, two_mul]

end PeriodicConstant

namespace PeriodicConstantApprox

lemma coordCube_unique_covers_vadd (L : ℝ) (hL : 0 < L) (v : cubeLattice d L hL) :
    ∀ x, ∃! g : cubeLattice d L hL, g +ᵥ x ∈ v +ᵥ coordCube d L := fun x => by
  have hvadd (a : cubeLattice d L hL) :
      a +ᵥ x ∈ v +ᵥ coordCube d L ↔ (a - v) +ᵥ x ∈ coordCube d L := by
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def, vadd_eq_add, sub_eq_add_neg,
      add_assoc, add_comm]
  obtain ⟨g, hg, hguniq⟩ := PeriodicConstant.coordCube_unique_covers (d := d) L hL x
  exact ⟨g + v, (hvadd _).2 (by simpa),
    fun _ ha => sub_eq_iff_eq_add.1 (hguniq _ <| (hvadd _).1 ha)⟩

lemma ball_subset_vadd_coordCube_of_mem_vadd_inner {L r : ℝ} (hL : 0 < L)
    {v : cubeLattice d L hL} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ v +ᵥ coordCubeInner d L r) :
    ball x r ⊆ v +ᵥ coordCube d L := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hball : ball y r ⊆ coordCube d L := ball_subset_coordCube_of_mem_inner hy
  intro z hz
  refine ⟨z - v, hball ?_, by simp [vadd_eq_add]⟩
  change dist z ((v : EuclideanSpace ℝ (Fin d)) + y) < r at hz
  rw [mem_ball, dist_eq_norm, show z - ↑v - y = z - (↑v + y) by abel, ← dist_eq_norm]
  exact hz

lemma finite_lattice_in_ball (L : ℝ) (hL : 0 < L) (R : ℝ) :
    Set.Finite {g : cubeLattice d L hL | (g : EuclideanSpace ℝ (Fin d)) ∈ ball 0 R} := by
  refine (Set.Finite.preimage_embedding (f := ⟨fun g : cubeLattice d L hL =>
    (g : EuclideanSpace ℝ (Fin d)), Subtype.val_injective⟩) (by
      simpa [cubeLattice] using ZSpan.setFinite_inter (b := cubeBasis d L hL)
        (s := ball (0 : EuclideanSpace ℝ (Fin d)) R) Metric.isBounded_ball)).subset fun g hg => ?_
  exact ⟨hg, g.property⟩

section CoordCubeCover

variable (L : ℝ) (hL : 0 < L)

noncomputable def coordCubeCover (x : EuclideanSpace ℝ (Fin d)) : cubeLattice d L hL :=
  Classical.choose (PeriodicConstant.coordCube_unique_covers L hL x)

lemma coordCubeCover_spec (x : EuclideanSpace ℝ (Fin d)) :
    coordCubeCover L hL x +ᵥ x ∈ coordCube d L :=
  (Classical.choose_spec (PeriodicConstant.coordCube_unique_covers L hL x)).1

lemma neg_coordCubeCover_mem_ball {C R : ℝ}
    (hC : coordCube d L ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) C)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 R) :
    ((-coordCubeCover L hL x : cubeLattice d L hL) :
        EuclideanSpace ℝ (Fin d)) ∈ ball 0 (R + C) := by
  set g := (coordCubeCover L hL x : EuclideanSpace ℝ (Fin d))
  rw [mem_ball_zero_iff, show ((-coordCubeCover L hL x : cubeLattice d L hL) :
    EuclideanSpace ℝ (Fin d)) = -g from rfl, norm_neg]
  linarith [show ‖x‖ < R by simpa [mem_ball_zero_iff] using hx,
    show ‖g + x‖ < C by simpa [mem_ball_zero_iff] using hC (by
      simpa [Submodule.vadd_def, vadd_eq_add] using coordCubeCover_spec L hL x),
    show ‖g‖ ≤ ‖g + x‖ + ‖x‖ by simpa [add_sub_cancel_right] using norm_sub_le (g + x) x]

end CoordCubeCover

lemma card_finite_lattice_in_ball_mul_volume_coordCube_le_volume_ball {L : ℝ} (hL : 0 < L)
    {R C : ℝ} (hC : coordCube d L ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) C) :
    let htSet :=
      PeriodicConstantApprox.finite_lattice_in_ball (d := d) L hL (R + C)
    let t : Finset (cubeLattice d L hL) := htSet.toFinset
    (t.card : ℝ≥0∞) * volume (coordCube d L) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + (2 * C))) := by
  intro htSet t
  have hvi : VAddInvariantMeasure (↥(cubeLattice d L hL)) (EuclideanSpace ℝ (Fin d))
      (MeasureTheory.volume) :=
    inferInstanceAs (VAddInvariantMeasure (cubeLattice d L hL).toAddSubgroup _ _)
  have hmcv : MeasurableConstVAdd (↥(cubeLattice d L hL)) (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun _ => measurable_const_vadd _⟩
  have hvadd : ∀ g : ↥(cubeLattice d L hL),
      volume (g +ᵥ coordCube d L) = volume (coordCube d L) :=
    fun g => @measure_vadd _ _ _ _ _ MeasureTheory.volume hvi g (coordCube d L)
  have hms : MeasurableSet (coordCube d L) := by
    rw [show coordCube d L = fundamentalDomain (cubeBasis d L hL) from
      (fundamentalDomain_cubeBasis_eq_coordCube L hL).symm]
    exact fundamentalDomain_measurableSet _
  calc (↑t.card : ℝ≥0∞) * volume (coordCube d L)
      = ∑ g ∈ t, volume (g +ᵥ coordCube d L) := by
        simp_rw [hvadd, Finset.sum_const]
        rw [nsmul_eq_mul]
    _ = volume (⋃ g ∈ t, g +ᵥ coordCube d L) := (measure_biUnion_finset
        (fun _ _ _ _ hgh => disjoint_vadd_of_unique_covers (d := d)
          (PeriodicConstant.coordCube_unique_covers L hL) hgh)
        (fun g _ => @MeasurableSet.const_vadd _ _ _ _ _ hmcv _ hms g)).symm
    _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + (2 * C))) := volume.mono <| by
        rintro y hy
        obtain ⟨g, hgT, x, hx, rfl⟩ := Set.mem_iUnion₂.1 hy
        have hg : (g : EuclideanSpace ℝ (Fin d)) ∈ ball 0 (R + C) :=
          htSet.mem_toFinset.1 (by simpa [t] using hgT)
        simp only [vadd_eq_add, mem_ball_zero_iff]
        linarith [norm_add_le (g : EuclideanSpace ℝ (Fin d)) x,
          mem_ball_zero_iff.mp (hC hx), mem_ball_zero_iff.mp hg]

section BoundaryControl

def constVec (d : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d => c)

lemma coordCube_boundary_half_add_ball_subset_outer_diff_inner (L : ℝ) :
    ((coordCube d L \ coordCubeInner d L (1 / 2)) +
        ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ⊆ ((constVec d (- (1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0) \
        coordCubeInner d L 1 := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  have hyi : ∀ i : Fin d, |y i| < (1 / 2 : ℝ) := fun i =>
    (abs_coord_le_norm y i).trans_lt (by simpa [mem_ball_zero_iff] using hy)
  refine ⟨Set.mem_vadd_set_iff_neg_vadd_mem.2 fun i => ?_, fun hz_inner => ?_⟩
  · simp only [coordCubeInner, coordCube, constVec, vadd_eq_add] at hx ⊢
    refine ⟨by simpa [add_assoc, add_left_comm, add_comm] using
      (by linarith [(hx.1 i).1, abs_lt.mp (hyi i)] : (0:ℝ) ≤ x i + y i + (1/2:ℝ)),
      by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (by linarith [(hx.1 i).2.le, abs_lt.mp (hyi i)] : x i + y i + (1/2:ℝ) ≤ L + 1)⟩
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, ¬ x i ∈ Set.Icc (1 / 2 : ℝ) (L - 1 / 2) := by
      simpa [coordCubeInner, Set.mem_ofPred_eq] using not_forall.mp hx.2
    rw [Set.mem_Icc, not_and_or] at hi
    have hz_i : (x i + y i) ∈ Set.Icc (1 : ℝ) (L - 1) := by
      simpa [coordCubeInner, Set.mem_ofPred_eq] using hz_inner i
    obtain hi | hi := hi <;> linarith [hz_i.1, hz_i.2, abs_lt.mp (hyi i)]

variable (S : EuclideanPacking d)

lemma card_mul_volume_ball_le_volume_outer_diff_inner {L : ℝ} (hL : 0 < L)
    (hSsep : S.separation = 1)
    {g : cubeLattice d L hL} {s : Finset (EuclideanSpace ℝ (Fin d))}
    (hs_centers : ∀ x ∈ s, x ∈ S.centers)
    (hs_boundary : ∀ x ∈ s,
      x ∈ (g +ᵥ coordCube d L) \ (g +ᵥ coordCubeInner d L (1 / 2))) :
    (s.card : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (2⁻¹ : ℝ)) ≤
      volume (((constVec d (- (1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0) \
        coordCubeInner d L 1) := by
  let r : ℝ := (1 / 2 : ℝ)
  have hdisj : (s : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun x => ball x r :=
    fun x hx y hy hxy => ball_disjoint_ball (by
      dsimp [r]; linarith [show (1 : ℝ) ≤ dist x y by
        simpa [hSsep] using S.separated (hs_centers x hx) (hs_centers y hy) hxy])
  have hsub : (⋃ x ∈ s, ball x r) ⊆
      g +ᵥ (((constVec d (- (1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0) \
            coordCubeInner d L 1) := fun y hy => by
    obtain ⟨x, hxS, hyBall⟩ : ∃ x ∈ s, y ∈ ball x r := by simpa using hy
    have hxB := hs_boundary x hxS
    set x0 : EuclideanSpace ℝ (Fin d) := (-(g : EuclideanSpace ℝ (Fin d))) +ᵥ x
    set y0 : EuclideanSpace ℝ (Fin d) := (-(g : EuclideanSpace ℝ (Fin d))) +ᵥ y
    have hvadd_eq : ∀ (v w : EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d))),
        v ∈ ((g : EuclideanSpace ℝ (Fin d)) +ᵥ S) ↔ -(g : EuclideanSpace ℝ (Fin d)) +ᵥ v ∈ S :=
      fun v w S => Set.mem_vadd_set_iff_neg_vadd_mem
    have hxB1' : x0 ∈ coordCube d L := Set.mem_vadd_set_iff_neg_vadd_mem.mp hxB.1
    have hxB2' : x0 ∉ coordCubeInner d L (1/2) := fun h => hxB.2
      (Set.mem_vadd_set_iff_neg_vadd_mem.mpr h)
    have hy0 : y0 ∈ ((constVec d (- (1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0) \
        coordCubeInner d L 1 := by
      apply coordCube_boundary_half_add_ball_subset_outer_diff_inner (d := d) L
      refine ⟨x0, ⟨hxB1', hxB2'⟩, y0 - x0, ?_, by simp [sub_eq_add_neg, add_left_comm]⟩
      have : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyBall
      simpa [Metric.mem_ball, dist_eq_norm, x0, y0, r] using this
    exact Set.mem_vadd_set_iff_neg_vadd_mem.mpr hy0
  calc (s.card : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (2⁻¹ : ℝ))
      = volume (⋃ x ∈ s, ball x r) := by
        rw [show (2⁻¹ : ℝ) = r by norm_num]
        simpa [Measure.addHaar_ball_center, mul_comm, mul_assoc] using
          (measure_biUnion_finset (μ := volume) hdisj (fun _ _ => measurableSet_ball)).symm
    _ ≤ volume (g +ᵥ (((constVec d (-(1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0) \
          coordCubeInner d L 1)) := volume.mono hsub
    _ = _ := by
      have inst_vim : VAddInvariantMeasure (↥(cubeLattice d L hL)) (EuclideanSpace ℝ (Fin d))
          (MeasureTheory.volume) :=
        inferInstanceAs (VAddInvariantMeasure (cubeLattice d L hL).toAddSubgroup _ _)
      exact @measure_vadd _ _ _ _ _ MeasureTheory.volume inst_vim g _

end BoundaryControl

lemma volume_cubeShell_eq_pow (L : ℝ) :
    volume (((constVec d (- (1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0) \
        coordCubeInner d L 1) =
      (ENNReal.ofReal (L + 1)) ^ d - (ENNReal.ofReal (L - 2)) ^ d := by
  simpa [measure_vadd, constVec, PeriodicConstant.volume_coordCubeInner] using
    measure_sdiff (μ := volume) (fun x hx => Set.mem_vadd_set_iff_neg_vadd_mem.2 fun i => by
      simp only [coordCubeInner, Set.mem_ofPred_eq, constVec, vadd_eq_add, one_div,
        WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply, Pi.neg_apply, neg_neg] at hx ⊢
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩ :
    coordCubeInner d L 1 ⊆ (constVec d (- (1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0)
      (show MeasurableSet (coordCubeInner d L 1) by
        simpa [PeriodicConstant.coordCubeInner_eq_preimage_ofLp] using
          (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc).preimage
            (PiLp.volume_preserving_ofLp (ι := Fin d)).measurable).nullMeasurableSet
      (by simp [PeriodicConstant.volume_coordCubeInner])

lemma toNNReal_covolume_cubeLattice (L : ℝ) (hL : 0 < L) :
    Real.toNNReal (ZLattice.covolume (cubeLattice d L hL) volume) =
      (volume (coordCube d L)).toNNReal := by
  simp [show ZLattice.covolume (cubeLattice d L hL) volume = (volume (coordCube d L)).toReal by
    simpa [Measure.real, fundamentalDomain_cubeBasis_eq_coordCube L hL] using
      ZLattice.covolume_eq_measure_fundamentalDomain (L := cubeLattice d L hL) (μ := volume)
        (by unfold cubeLattice; exact ZSpan.isAddFundamentalDomain (cubeBasis d L hL) volume :
          IsAddFundamentalDomain (cubeLattice d L hL)
            (fundamentalDomain (cubeBasis d L hL)) volume)]

lemma periodize_cube_density_eq (hd : 0 < d) (S : EuclideanPacking d) (hSsep : S.separation = 1)
    {L : ℝ} (hL : 0 < L) {g : cubeLattice d L hL}
    (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hF_centers : ∀ x ∈ F, x ∈ S.centers)
    (hF_inner : ∀ x ∈ F, x ∈ g +ᵥ coordCubeInner d L (2⁻¹ : ℝ)) :
    ∃ P : PeriodicPacking d, P.separation = 1 ∧ P.upperDensity =
        (F.card : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (2⁻¹ : ℝ)) /
          Real.toNNReal (ZLattice.covolume (cubeLattice d L hL) volume) := by
  let D : Set (EuclideanSpace ℝ (Fin d)) := g +ᵥ coordCube d L
  let Fset : Set (EuclideanSpace ℝ (Fin d)) := (F : Set (EuclideanSpace ℝ (Fin d)))
  have hD_unique := PeriodicConstantApprox.coordCube_unique_covers_vadd L hL g
  let P : PeriodicPacking d :=
    periodize_to_periodicSpherePacking (d := d) S (Λ := cubeLattice d L hL) D Fset
      (hD_unique_covers := hD_unique) (hF_centers := by assumption)
      (hF_ball := fun x hx => ball_subset_vadd_coordCube_of_mem_vadd_inner hL <| by
        simpa [hSsep] using hF_inner x (by simpa [Fset] using hx))
  have hPsep : P.separation = 1 := by simpa [P, hSsep]
  have hnumReps : P.numReps = F.card := by
    exact_mod_cast show (P.numReps : ENat) = (F.card : ENat) by
      simpa [show P.centers ∩ D = Fset by
        simpa [P, periodize_to_periodicSpherePacking, Fset] using
          periodizedCenters_inter_eq_of_subset (d := d) (Λ := cubeLattice d L hL) (D := D)
            (F := Fset) (fun x hx => by
              rcases hF_inner x (by simpa [Fset] using hx) with ⟨a, ha, rfl⟩
              exact ⟨a, fun i => ⟨(by norm_num : (0:ℝ) < _).le.trans (ha i).1,
                (ha i).2.trans_lt (sub_lt_self _ (by norm_num))⟩, rfl⟩)
            hD_unique, Fset, Set.encard_coe_eq_coe_finsetCard] using
        (P.encard_centers_inter_isFundamentalDomain (d := d) (D := D)
          (by simpa [D, Submodule.vadd_def, vadd_eq_add] using
            (PeriodicConstant.isBounded_coordCube L hL).vadd (g : EuclideanSpace ℝ (Fin d)) :
            IsBounded D) hD_unique hd).symm
  refine ⟨P, hPsep, ?_⟩
  rw [P.upperDensity_eq' hd, hnumReps, hPsep, one_div, ENat.toENNReal_coe]
  rfl

lemma tendsto_volume_cubeShell_div_volume_coordCube_zero :
    Tendsto
        (fun L : ℝ =>
          volume (((constVec d (- (1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0) \
              coordCubeInner d L 1) /
            volume (coordCube d L))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
  let f : ℝ → ℝ := fun L : ℝ => ((L + 1) ^ d - (L - 2) ^ d) / (L ^ d)
  have hf : Tendsto f atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun L : ℝ => (1 + L⁻¹) ^ d) atTop (𝓝 (1 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).pow d
    have h2 : Tendsto (fun L : ℝ => (1 - 2 * L⁻¹) ^ d) atTop (𝓝 (1 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero)).pow d
    refine (by simpa using h1.sub h2 :
      Tendsto (fun L : ℝ => (1 + L⁻¹) ^ d - (1 - 2 * L⁻¹) ^ d) atTop (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
    change (1 + L⁻¹) ^ d - (1 - 2 * L⁻¹) ^ d = ((L + 1) ^ d - (L - 2) ^ d) / (L ^ d)
    rw [sub_div]; congr 1 <;> rw [← div_pow] <;> congr 1 <;> field_simp
  refine (show Tendsto (fun L : ℝ => ENNReal.ofReal (f L)) atTop (𝓝 (0 : ℝ≥0∞)) by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hf).congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with L hL2
  have hL2' : 0 ≤ L - 2 := by linarith
  rw [volume_cubeShell_eq_pow L, show volume (coordCube d L) = (ENNReal.ofReal L) ^ d by
      simpa using PeriodicConstant.volume_coordCube L,
    ← ENNReal.ofReal_pow (by linarith : (0:ℝ) ≤ L + 1), ← ENNReal.ofReal_pow hL2',
    ← ENNReal.ofReal_pow (by linarith : (0:ℝ) ≤ L), ← ENNReal.ofReal_sub _ (pow_nonneg hL2' d)]
  simpa [f] using ENNReal.ofReal_div_of_pos (x := (L + 1)^d - (L - 2)^d) (pow_pos (by linarith) d)

/-- Pick `L > 0` and `C > 0` with `coordCube d L ⊆ ball 0 C` and the cube-shell error
`volume(shell) / volume(coordCube)` smaller than the headroom `c - b`. -/
private lemma exists_L_and_C_for_cubeShellErr_lt {b c : ℝ≥0∞} (hbc : b < c) :
    ∃ L : ℝ, 0 < L ∧ ∃ C : ℝ, 0 < C ∧
      coordCube d L ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) C ∧
      volume (((constVec (d := d) (-(1 / 2 : ℝ))) +ᵥ coordCubeInner d (L + 1) 0) \
          coordCubeInner d L 1) / volume (coordCube d L) < c - b := by
  obtain ⟨L, hLpos, hLerr⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (tendsto_volume_cubeShell_div_volume_coordCube_zero.eventually
      (Iio_mem_nhds (tsub_pos_of_lt hbc)))).exists
  obtain ⟨C, hC⟩ : ∃ C : ℝ, coordCube d L ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) C := by
    simpa using (PeriodicConstant.isBounded_coordCube L hLpos).subset_ball 0
  have hCpos : 0 < C := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      hC (by simp [coordCube, hLpos] : (0 : EuclideanSpace ℝ (Fin d)) ∈ coordCube d L)
  exact ⟨L, hLpos, C, hCpos, hC, hLerr⟩

/-- Given `c < S.upperDensity` and headroom `δ < c`, find `R > 0` with `c < S.densityAtRadius R`
and the ball-volume ratio bound `δ < c * volume(ball R) / volume(ball (R + Cshift))`. -/
private lemma exists_R_finiteDensity_gt_and_ratio_gt (hd : 0 < d)
    (S : EuclideanPacking d) {c : ℝ≥0∞} (hcS : c < S.upperDensity) {δ : ℝ≥0∞} (hδc : δ < c)
    (Cshift : ℝ) :
    ∃ R : ℝ, c < S.densityAtRadius R ∧ 0 < R ∧
      δ < c * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) /
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + Cshift))) := by
  let ratio : ℝ → ℝ≥0∞ := fun R : ℝ =>
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) /
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + Cshift))
  exact ((frequently_lt_of_lt_limsup (h := by simpa [EuclideanPacking.upperDensity] using hcS) :
    ∃ᶠ R in (atTop : Filter ℝ), c < S.densityAtRadius R).and_eventually
    ((eventually_gt_atTop (0 : ℝ)).and
      ((show Tendsto (fun R : ℝ => c * ratio R) atTop (𝓝 c) by
        simpa [mul_one] using ENNReal.Tendsto.const_mul (a := c)
          (by simpa [ratio, add_zero] using
            volume_ball_ratio_tendsto_nhds_one'' (C := (0 : ℝ)) (C' := Cshift) hd :
            Tendsto ratio atTop (𝓝 (1 : ℝ≥0∞)))).eventually
        (Ioi_mem_nhds hδc)))).exists

/-- Pigeonhole step: among the finitely many lattice translates of `coordCube d L` meeting
`ball 0 (R₁ + C)`, some translate `g0` contains at least `s.card / t.card` of the centers in
`s = S.centers ∩ ball 0 R₁`. The resulting cell `sg ⊆ s` satisfies the volume comparison
`s.encard * volume(coordCube) ≤ sg.card * volume(ball (R₁ + 2 * C))`. -/
private lemma exists_pigeonhole_lattice_cell {L : ℝ} (hL : 0 < L) {C : ℝ}
    (hC : coordCube d L ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) C)
    (S : EuclideanPacking d) {R₁ : ℝ} (hR₁ : 0 < R₁ + C) :
    ∃ g0 : cubeLattice d L hL, ∃ sg : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ sg, x ∈ S.centers) ∧ (∀ x ∈ sg, x ∈ g0 +ᵥ coordCube d L) ∧
        ((S.centers ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R₁).encard : ℝ≥0∞) *
            volume (coordCube d L) ≤
          (sg.card : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R₁ + 2 * C)) := by
  have hX : (S.centers ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R₁).Finite :=
    (S.finite_centers_inter_closedBall 0 R₁).subset
      (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  let s : Finset (EuclideanSpace ℝ (Fin d)) := hX.toFinset
  let htSet := finite_lattice_in_ball (d := d) L hL (R₁ + C)
  let t : Finset (cubeLattice d L hL) := htSet.toFinset
  let f : EuclideanSpace ℝ (Fin d) → cubeLattice d L hL := fun x => -coordCubeCover L hL x
  have hf_maps : (s : Set (EuclideanSpace ℝ (Fin d))).MapsTo f t := fun _ hx =>
    htSet.mem_toFinset.2 <| neg_coordCubeCover_mem_ball L hL hC (hX.mem_toFinset.1 hx).2
  obtain ⟨g0, _, hg0max⟩ := Finset.exists_max_image t (fun g => (s.filter fun x => f x = g).card)
    ⟨0, htSet.mem_toFinset.2 (by simp [Metric.mem_ball]; linarith)⟩
  let sg : Finset (EuclideanSpace ℝ (Fin d)) := s.filter fun x => f x = g0
  refine ⟨g0, sg, fun x hx => (hX.mem_toFinset.1 (Finset.mem_filter.1 hx).1).1,
    fun x hx => ?_, ?_⟩
  · have h : g0 = -coordCubeCover L hL x := (Finset.mem_filter.1 hx).2.symm
    refine h ▸ Set.mem_vadd_set_iff_neg_vadd_mem.mpr ?_
    simpa [neg_neg] using coordCubeCover_spec L hL x
  · have hs_le : (s.card : ℝ≥0∞) ≤ (t.card : ℝ≥0∞) * (sg.card : ℝ≥0∞) := by
      exact_mod_cast by simpa [Finset.card_eq_sum_card_fiberwise hf_maps, Finset.sum_const] using
        Finset.sum_le_sum hg0max
    have ht_vol : ((t.card : ℝ≥0∞) * volume (coordCube d L)) ≤
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R₁ + 2 * C)) :=
      card_finite_lattice_in_ball_mul_volume_coordCube_le_volume_ball hL hC
    have hs_enc : ((S.centers ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R₁).encard : ℝ≥0∞) = s.card :=
      congrArg ((↑) : ENat → ℝ≥0∞) hX.encard_eq_coe_toFinset_card
    calc ((S.centers ∩ ball _ R₁).encard : ℝ≥0∞) * volume (coordCube d L)
        = (s.card : ℝ≥0∞) * volume (coordCube d L) := by rw [hs_enc]
      _ ≤ (t.card : ℝ≥0∞) * (sg.card : ℝ≥0∞) * volume (coordCube d L) :=
          mul_le_mul_left hs_le _
      _ = (sg.card : ℝ≥0∞) * ((t.card : ℝ≥0∞) * volume (coordCube d L)) := by ac_rfl
      _ ≤ _ := mul_le_mul_right ht_vol _

/-- From the pigeonhole volume comparison, a density-ratio lower bound, and a finite-density bound,
derive that `δ < sg.card * volBall / volCube` where `volBall = volume(ball 0 (2⁻¹))` and
`volCube = volume(coordCube d L)`. -/
private lemma sg_card_mul_volBall_div_volCube_gt (_hd : 0 < d)
    (S : EuclideanPacking d) (hSsep : S.separation = 1) {L : ℝ} (hL : 0 < L) {R Cshift : ℝ}
    (hRC : 0 < R + Cshift) {c δ : ℝ≥0∞} (hcR : c < S.densityAtRadius R)
    (hRratio : δ < c * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) /
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + Cshift))))
    {sg : Finset (EuclideanSpace ℝ (Fin d))}
    (hs_mul : ((S.centers ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2⁻¹)).encard : ℝ≥0∞) *
        volume (coordCube d L) ≤
          (sg.card : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + Cshift))) :
    δ < (sg.card : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (2⁻¹ : ℝ)) /
      volume (coordCube d L) := by
  set volCube := volume (coordCube d L)
  set volBall := volume (ball (0 : EuclideanSpace ℝ (Fin d)) (2⁻¹ : ℝ))
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + Cshift))
  have hvolCube_ne0 : volCube ≠ 0 := by
    simpa [volCube, PeriodicConstant.volume_coordCube L] using
      pow_ne_zero d (ENNReal.ofReal_pos.mpr hL).ne'
  have hvolCube_ne_top : volCube ≠ ∞ :=
    (PeriodicConstant.isBounded_coordCube L hL).measure_lt_top.ne
  have hc_ratio : c * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) / V) <
      ((S.centers ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2⁻¹)).encard : ℝ≥0∞) * volBall / V :=
      by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      ENNReal.div_lt_div_right
        ((Metric.measure_ball_pos volume _ hRC).ne.symm : V ≠ 0)
        (MeasureTheory.measure_ball_lt_top (μ := volume)).ne
        (ENNReal.mul_lt_of_lt_div <| hcR.trans_le <| by
          simpa [hSsep, volBall, add_assoc, add_left_comm, add_comm] using S.densityAtRadius_le R :
        c * volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) <
        ((S.centers ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2⁻¹)).encard : ℝ≥0∞) * volBall)
  refine (hRratio.trans hc_ratio).trans_le ?_
  have := mul_le_mul_left (show ((S.centers ∩ ball 0 (R + 2⁻¹)).encard : ℝ≥0∞) / V ≤
      (sg.card : ℝ≥0∞) / volCube by
    have h := ENNReal.div_le_div_right (ENNReal.div_le_of_le_mul hs_mul) volCube
    rwa [show ∀ a c : ℝ≥0∞, ((a * volCube) / c) / volCube = a / c from fun a c => by
      simp only [div_eq_mul_inv,
        show a * volCube * c⁻¹ * volCube⁻¹ = a * c⁻¹ * (volCube * volCube⁻¹) by ring,
        ENNReal.mul_inv_cancel hvolCube_ne0 hvolCube_ne_top, mul_one]] at h) volBall
  simp only [div_eq_mul_inv] at this ⊢; convert this using 1 <;> ring

/-- From a finset `sg` of centers in `g0 +ᵥ coordCube d L` satisfying `sg.card * volBall / volCube`
exceeding some bound `δ + shellVol / volCube`, construct a periodic packing `P` with separation `1`
and density `> δ`. The inner-cube filtering bounds the boundary contribution by `shellVol`. -/
private lemma exists_periodicSpherePacking_density_gt_aux (hd : 0 < d)
    (S : EuclideanPacking d) (hSsep : S.separation = 1) {L : ℝ} (hL : 0 < L)
    {g0 : cubeLattice d L hL} {sg : Finset (EuclideanSpace ℝ (Fin d))} {δ : ℝ≥0∞}
    (hsg_centers : ∀ x ∈ sg, x ∈ S.centers) (hsg_memCube : ∀ x ∈ sg, x ∈ g0 +ᵥ coordCube d L)
    (hsg_density : δ + volume (((constVec (d := d) (-(1 / 2 : ℝ))) +ᵥ
            coordCubeInner d (L + 1) 0) \ coordCubeInner d L 1) / volume (coordCube d L) <
        (sg.card : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (2⁻¹ : ℝ)) /
          volume (coordCube d L)) :
    ∃ P : PeriodicPacking d, P.separation = 1 ∧ δ < P.upperDensity := by
  set shellVol : ℝ≥0∞ := volume (((constVec (d := d) (-(1 / 2 : ℝ))) +ᵥ
      coordCubeInner d (L + 1) 0) \ coordCubeInner d L 1)
  set volCube : ℝ≥0∞ := volume (coordCube d L)
  set volBall : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) (2⁻¹ : ℝ))
  have hvolCube_ne_top : volCube ≠ ∞ :=
    (PeriodicConstant.isBounded_coordCube L hL).measure_lt_top.ne
  let innerSet : Set (EuclideanSpace ℝ (Fin d)) := g0 +ᵥ coordCubeInner d L (1 / 2 : ℝ)
  let : DecidablePred (fun x : EuclideanSpace ℝ (Fin d) => x ∈ innerSet) := Classical.decPred _
  let F : Finset (EuclideanSpace ℝ (Fin d)) := sg.filter fun x => x ∈ innerSet
  let sb : Finset (EuclideanSpace ℝ (Fin d)) := sg.filter fun x => x ∉ innerSet
  have hsb_vol : (sb.card : ℝ≥0∞) * volBall ≤ shellVol := by
    simpa [volBall, shellVol, constVec] using
      card_mul_volume_ball_le_volume_outer_diff_inner S hL hSsep
        (fun x hx => hsg_centers x (Finset.mem_filter.1 hx).1)
        (fun x hx => ⟨hsg_memCube x (Finset.mem_filter.1 hx).1, by
          simpa [innerSet] using (Finset.mem_filter.1 hx).2⟩)
  obtain ⟨P, hPsep, hPdens⟩ := periodize_cube_density_eq hd S hSsep hL F
    (fun x hx => hsg_centers x (Finset.mem_filter.1 hx).1)
    (fun x hx => by simpa [innerSet] using (Finset.mem_filter.1 hx).2)
  have hPdens' : P.upperDensity = (F.card : ℝ≥0∞) * volBall / volCube := by
    simpa [volBall, show (Real.toNNReal (ZLattice.covolume (cubeLattice d L hL) volume) : ℝ≥0∞) =
        volCube by rw [show Real.toNNReal (ZLattice.covolume (cubeLattice d L hL) volume) =
          volCube.toNNReal by simpa [volCube] using toNNReal_covolume_cubeLattice (d := d) L hL,
        ENNReal.coe_toNNReal hvolCube_ne_top]] using hPdens
  refine ⟨P, hPsep, (lt_tsub_iff_right.mpr hsg_density).trans_le (tsub_le_iff_right.2 ?_)⟩
  have hsplit : (sg.card : ℝ≥0∞) * volBall =
      (F.card : ℝ≥0∞) * volBall + (sb.card : ℝ≥0∞) * volBall := by
    rw [show (sg.card : ℝ≥0∞) = (F.card : ℝ≥0∞) + (sb.card : ℝ≥0∞) by exact_mod_cast
      (Finset.card_filter_add_card_filter_not (s := sg) (p := fun x => x ∈ innerSet)).symm, add_mul]
  simpa [hPdens', div_eq_mul_inv, mul_add, add_mul, mul_assoc, shellVol] using
    ENNReal.div_le_div_right (hsplit ▸ add_le_add_right hsb_vol _ :
      (sg.card : ℝ≥0∞) * volBall ≤ (F.card : ℝ≥0∞) * volBall + shellVol) volCube

end PeriodicConstantApprox

theorem exists_periodicSpherePacking_sep_one_density_gt_of_lt_density (hd : 0 < d)
    (S : EuclideanPacking d) (hSsep : S.separation = 1) {b : ℝ≥0∞} (hb : b < S.upperDensity) :
    ∃ P : PeriodicPacking d, P.separation = 1 ∧ b < P.upperDensity := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨c, hbc, hcS⟩ := exists_between hb
  obtain ⟨L, hLpos, C, hCpos, hC, hLerr⟩ :=
    PeriodicConstantApprox.exists_L_and_C_for_cubeShellErr_lt (d := d) hbc
  obtain ⟨R, hcR, hRpos, hRratio⟩ := PeriodicConstantApprox.exists_R_finiteDensity_gt_and_ratio_gt
    hd S hcS (lt_tsub_iff_left.mp hLerr) ((2⁻¹ : ℝ) + 2 * C)
  obtain ⟨g0, sg, hsg_centers, hsg_memCube, hs_mul⟩ :=
    PeriodicConstantApprox.exists_pigeonhole_lattice_cell hLpos hC S
      (show (0 : ℝ) < R + 2⁻¹ + C by positivity)
  exact PeriodicConstantApprox.exists_periodicSpherePacking_density_gt_aux hd S hSsep hLpos
    hsg_centers hsg_memCube
    (PeriodicConstantApprox.sg_card_mul_volBall_div_volCube_gt hd S hSsep hLpos
      (by positivity) hcR hRratio
      (by simpa [show R + 2⁻¹ + 2 * C = R + ((2⁻¹ : ℝ) + 2 * C) by ring] using hs_mul))


/-- **Periodic packings are dense among packings.** For every $d > 0$, the periodic sphere-packing
constant `periodicPackingDensity d`, the supremum of the upper densities of the periodic packings in
$\mathbb{R}^d$, equals the sphere-packing constant `euclideanPackingDensity d`, the supremum of the
upper densities of all Euclidean packings in $\mathbb{R}^d$. -/
public theorem periodicPackingDensity_eq_euclideanPackingDensity (hd : 0 < d) :
    periodicPackingDensity d = euclideanPackingDensity d := by
  rw [periodicPackingDensity_eq_iSup_separation_eq_one,
    euclideanPackingDensity_eq_iSup_separation_eq_one]
  refine le_antisymm (iSup₂_le fun P hPsep =>
    (le_iSup (fun _ : (P.toEuclideanPacking).separation = 1 ↦
      (P.toEuclideanPacking).upperDensity) hPsep).trans
      <| le_iSup (fun S : EuclideanPacking d ↦ ⨆ (_ : S.separation = 1), S.upperDensity)
        P.toEuclideanPacking) (iSup₂_le fun S hSsep => le_of_forall_lt fun a ha => ?_)
  obtain ⟨b, hab, hbS⟩ := exists_between ha
  obtain ⟨P, hPsep, hbP⟩ :=
    exists_periodicSpherePacking_sep_one_density_gt_of_lt_density hd S hSsep hbS
  exact hab.trans (hbP.trans_le (le_iSup_of_le P (le_iSup_of_le hPsep le_rfl)))

end PeriodicPackingBoundaryControl

open scoped FourierTransform ENNReal SchwartzMap BigOperators RealInnerProductSpace
open MeasureTheory Complex Real Bornology Module MathlibExt.EuclideanLattice

section LPPrereqs

variable {d : ℕ} [Fact (0 < d)]
variable (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Convenience: `Fin d` is nonempty when `0 < d`. -/
instance instNonemptyFin : Nonempty (Fin d) := ⟨0, Fact.out⟩

noncomputable section

section FourierInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
  (f : 𝓢(V, E))

/-- Fourier inversion for Schwartz functions. -/
@[simp]
theorem fourierInv_fourier_coe : 𝓕⁻ (𝓕 ⇑f) = f := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]; simp

end FourierInversion
section Integration

open MeasureTheory Filter

variable {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
  [MeasureSpace E] [BorelSpace E]
variable [(volume : Measure E).IsAddLeftInvariant] [(volume : Measure E).Regular]
  [NeZero (volume : Measure E)]

instance instIsOpenPosMeasureVolume : (volume : Measure E).IsOpenPosMeasure :=
  isOpenPosMeasure_of_addLeftInvariant_of_regular

/-- If `f` is continuous, integrable, and pointwise nonnegative, then `∫ f = 0` iff `f = 0`.
This uses that an additive-invariant regular measure is positive on nonempty open sets. -/
theorem integral_eq_zero_iff_of_continuous_of_nonneg {f : E → ℝ} (hf₁ : Continuous f)
    (hf₂ : Integrable f) (hnn : ∀ x, 0 ≤ f x) : ∫ (v : E), f v = 0 ↔ f = 0 := by
  refine ⟨fun hintf => funext fun x => ?_, fun hf => by simp [hf]⟩
  by_contra hx
  exact (MeasureTheory.Measure.measure_pos_of_mem_nhds volume
      ((isOpen_lt continuous_const hf₁).mem_nhds (lt_of_le_of_ne (hnn x) (Ne.symm hx)))).ne'
    (measure_mono_null (fun (y : E) (hy : 0 < f y) => hy.ne')
      ((integral_eq_zero_iff_of_nonneg hnn hf₂).1 hintf))

end Integration

end

end LPPrereqs


namespace LPBound
variable {d : ℕ}

namespace LPBoundAux

variable (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]

/-- A Schwartz function has summable norms on any translate of a `ℤ`-lattice. -/
lemma summable_norm_comp_add_zlattice (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (a : EuclideanSpace ℝ (Fin d)) :
    Summable (fun ℓ : Λ => ‖f (a + (ℓ : EuclideanSpace ℝ (Fin d)))‖) := by
  let k : ℕ := Module.finrank ℤ Λ + 2
  obtain ⟨C, _hCpos, hC⟩ := f.decay k 0
  set b : EuclideanSpace ℝ (Fin d) := -a
  refine Summable.of_norm_bounded_eventually
    (f := fun ℓ : Λ => ‖f (a + (ℓ : EuclideanSpace ℝ (Fin d)))‖)
    (g := fun ℓ : Λ => (C + 1) * ‖(ℓ : EuclideanSpace ℝ (Fin d)) - b‖⁻¹ ^ k) ?_ ?_
  · simpa [mul_assoc] using
      (ZLattice.summable_norm_sub_inv_pow (L := Λ) (n := k) (by simp [k]) b).mul_left (C + 1)
  · let : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
    have hclosed : IsClosed (X := EuclideanSpace ℝ (Fin d)) (Λ : Set (EuclideanSpace ℝ (Fin d))) :=
      AddSubgroup.isClosed_of_discreteTopology (U := Λ.toAddSubgroup)
    refine (show ({ℓ : Λ | ‖(ℓ : EuclideanSpace ℝ (Fin d)) - b‖ ≤ (1 : ℝ)} : Set Λ).Finite by
      simpa [Set.preimage, Metric.mem_closedBall, dist_eq_norm, and_true] using
        (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
          Metric.isBounded_closedBall hclosed).preimage_embedding
          (f := (⟨Subtype.val, Subtype.coe_injective⟩ : Λ ↪ EuclideanSpace ℝ (Fin d)))).subset
            fun ℓ hfail => ?_
    by_contra hlarge
    have hpos : 0 < ‖(ℓ : EuclideanSpace ℝ (Fin d)) - b‖ ^ k :=
      pow_pos (lt_of_lt_of_le one_pos (lt_of_not_ge hlarge).le) _
    have hdec :
        ‖(ℓ : EuclideanSpace ℝ (Fin d)) - b‖ ^ k *
          ‖f (a + (ℓ : EuclideanSpace ℝ (Fin d)))‖ ≤ C := by
      simpa [show ‖a + (ℓ : EuclideanSpace ℝ (Fin d))‖ =
          ‖(ℓ : EuclideanSpace ℝ (Fin d)) - b‖ by simp [b, sub_eq_add_neg, add_comm],
        norm_iteratedFDeriv_zero] using hC (a + (ℓ : EuclideanSpace ℝ (Fin d)))
    refine hfail (by simpa [div_eq_mul_inv, inv_pow] using
      ((le_div_iff₀' hpos).2 hdec).trans (by
        simpa [div_eq_mul_inv, mul_assoc] using
          mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
            (by positivity : 0 ≤ (‖(ℓ : EuclideanSpace ℝ (Fin d)) - b‖ ^ k)⁻¹)))

end LPBoundAux

namespace LPBoundSummability

open LPBound.LPBoundAux

variable (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]
variable (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (a : EuclideanSpace ℝ (Fin d))

/-- A Schwartz function is summable on any translate of a discrete `ℤ`-lattice. -/
theorem summable_lattice_translate :
    Summable (fun ℓ : Λ => f (a + (ℓ : EuclideanSpace ℝ (Fin d)))) :=
  Summable.of_norm (summable_norm_comp_add_zlattice (Λ := Λ) f a)

/-- The real part of a Schwartz function is summable on any translate of a discrete `ℤ`-lattice. -/
theorem summable_lattice_translate_re :
    Summable (fun ℓ : Λ => (f (a + (ℓ : EuclideanSpace ℝ (Fin d)))).re) :=
  Complex.reCLM.summable (summable_lattice_translate (Λ := Λ) f a)

end LPBoundSummability

/-- A discrete `ℤ`-lattice has a discrete dual submodule (for the Euclidean inner product). -/
instance instDiscreteTopologyDualSubmodule (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    DiscreteTopology
      (LinearMap.BilinForm.dualSubmodule (B := innerₗ (EuclideanSpace ℝ (Fin d))) Λ) := by
  let bZ : Basis (Module.Free.ChooseBasisIndex ℤ Λ) ℤ Λ := Module.Free.chooseBasis ℤ Λ
  have hB : LinearMap.BilinForm.Nondegenerate (innerₗ (EuclideanSpace ℝ (Fin d)) :
      LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))) := by
    constructor <;> intro x hx <;>
      exact inner_self_eq_zero.1 (by simpa [innerₗ_apply_apply] using hx x : ⟪x, x⟫ = (0 : ℝ))
  exact (show LinearMap.BilinForm.dualSubmodule (B := innerₗ (EuclideanSpace ℝ (Fin d))) Λ =
      Submodule.span ℤ (Set.range
        (LinearMap.BilinForm.dualBasis (B := innerₗ (EuclideanSpace ℝ (Fin d)))
          hB (bZ.ofZLatticeBasis ℝ Λ))) by
    simpa [bZ.ofZLatticeBasis_span (K := ℝ) (L := Λ)] using
      LinearMap.BilinForm.dualSubmodule_span_of_basis (B := innerₗ (EuclideanSpace ℝ (Fin d)))
        (R := ℤ) (S := ℝ) (M := EuclideanSpace ℝ (Fin d)) hB (bZ.ofZLatticeBasis ℝ Λ)) ▸
    inferInstance

noncomputable section

/-- Equivalence `((P.centers ∩ D) × P.lattice) ≃ P.centers` from a unique-covering assumption. -/
def centersInterProdEquiv (P : PeriodicPacking d) [Nonempty P.centers]
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) :
    (↑(P.centers ∩ D) × P.lattice) ≃ P.centers := by
  have hcover :
      ∀ x : P.centers, ∃! g : P.lattice, g +ᵥ (x : EuclideanSpace ℝ (Fin d)) ∈ P.centers ∩ D :=
    fun x =>
      let ⟨g, hg, hguniq⟩ := hD_unique_covers (x : EuclideanSpace ℝ (Fin d))
      ⟨g, ⟨P.lattice_action g.property x.property, hg⟩, fun g' hg' => hguniq g' hg'.2⟩
  let cover : P.centers → P.lattice := fun x => Classical.choose (hcover x)
  let repr : P.centers → ↑(P.centers ∩ D) := fun x =>
    ⟨cover x +ᵥ (x : EuclideanSpace ℝ (Fin d)), (Classical.choose_spec (hcover x)).1⟩
  let toCenter : ↑(P.centers ∩ D) × P.lattice → P.centers := fun p =>
    ⟨p.2 +ᵥ (p.1 : EuclideanSpace ℝ (Fin d)), P.lattice_action p.2.property p.1.property.1⟩
  let toPair : P.centers → ↑(P.centers ∩ D) × P.lattice := fun x => (repr x, -cover x)
  refine { toFun := toCenter, invFun := toPair, left_inv := ?_, right_inv := ?_ }
  · intro p
    have hcov : cover (toCenter p) = -p.2 :=
      ((Classical.choose_spec (hcover (toCenter p))).2 (-p.2)
        (by
          simp only [toCenter]
          rw [show -p.2 +ᵥ (p.2 +ᵥ (p.1 : EuclideanSpace ℝ (Fin d))) =
            (p.1 : EuclideanSpace ℝ (Fin d)) from neg_vadd_vadd p.2 _]
          exact p.1.property)).symm
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [toPair, repr, toCenter, hcov]
      exact neg_vadd_vadd _ _
    · simp [toPair, hcov]
  · exact fun x => Subtype.ext (by
      simp only [toPair, repr, toCenter]
      exact neg_vadd_vadd _ _)

/-- Image of `centersInterProdEquiv` differs from `(x, ℓ)` by adding `ℓ`. -/
private lemma centersInterProdEquiv_sub (P : PeriodicPacking d) [Nonempty P.centers]
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)) (ℓ : P.lattice) :
    ((centersInterProdEquiv (P := P) (D := D) hD_unique_covers (x, ℓ) :
        EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))) =
      (x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) +
        (ℓ : EuclideanSpace ℝ (Fin d)) := by
  simp [centersInterProdEquiv, Submodule.vadd_def, sub_eq_add_neg, add_assoc, add_left_comm,
    add_comm]

/-- Summability for the product reindexed Schwartz sum used in
`tsum_centers_eq_tsum_centersInter_centersInter_lattice`. -/
private lemma summable_prod_schwartz_re (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (P : PeriodicPacking d) [Nonempty P.centers]
    {D : Set (EuclideanSpace ℝ (Fin d))} [Finite ↑(P.centers ∩ D)]
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D) :
    Summable (fun p : ↑(P.centers ∩ D) × P.lattice => ∑' y : ↑(P.centers ∩ D),
      (f ((centersInterProdEquiv (P := P) (D := D) hD_unique_covers p :
        EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))).re) := by
  let : Fintype ↑(P.centers ∩ D) := Fintype.ofFinite _
  simp_rw [tsum_fintype]
  refine summable_sum fun y _ => Summable.of_norm_bounded
    (g := fun p : ↑(P.centers ∩ D) × P.lattice =>
      ‖f ((p.1 : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) +
        (p.2 : EuclideanSpace ℝ (Fin d)))‖) ?_ ?_
  · refine (summable_prod_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun x => by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (LPBound.LPBoundAux.summable_norm_comp_add_zlattice (Λ := P.lattice) f
          ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))), Summable.of_finite⟩
  · rintro ⟨x, ℓ⟩
    simpa [centersInterProdEquiv_sub P hD_unique_covers x y ℓ, Real.norm_eq_abs] using
      Complex.abs_re_le_norm (f ((centersInterProdEquiv (P := P) (D := D)
        hD_unique_covers (x, ℓ) : EuclideanSpace ℝ (Fin d)) -
          (y : EuclideanSpace ℝ (Fin d))))

/-- Commute the `ℓ`-sum past the finite `y`-sum after reindexing by `centersInterProdEquiv`. -/
private lemma tsum_lattice_tsum_centersInter_swap (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (P : PeriodicPacking d) [Nonempty P.centers]
    {D : Set (EuclideanSpace ℝ (Fin d))} [Finite ↑(P.centers ∩ D)]
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (x : ↑(P.centers ∩ D)) :
    (∑' (ℓ : P.lattice), ∑' (y : ↑(P.centers ∩ D)),
      (f ((centersInterProdEquiv (P := P) (D := D) hD_unique_covers (x, ℓ) :
        EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))).re) =
      ∑' (y : ↑(P.centers ∩ D)), ∑' (ℓ : P.lattice),
        (f ((centersInterProdEquiv (P := P) (D := D) hD_unique_covers (x, ℓ) :
          EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))).re := by
  let : Fintype ↑(P.centers ∩ D) := Fintype.ofFinite _
  simpa [tsum_fintype] using
    (Summable.tsum_finsetSum (s := (Finset.univ : Finset ↑(P.centers ∩ D))) (fun y _ =>
      (summable_congr fun b => congrArg Complex.re (congrArg (⇑f)
          (centersInterProdEquiv_sub P hD_unique_covers x y b))).mpr
        (LPBound.LPBoundSummability.summable_lattice_translate_re
          (Λ := P.lattice) (f := f)
          ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))))))

/-- Reindex the `x : P.centers` sum as a `x₀ : P.centers ∩ D` sum over lattice translates,
the periodic decomposition used in `LPBound.lean`. -/
lemma tsum_centers_eq_tsum_centersInter_centersInter_lattice
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (P : PeriodicPacking d) [Nonempty P.centers]
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_isBounded : Bornology.IsBounded D)
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (hd : 0 < d) :
    ∑' (x : P.centers) (y : ↑(P.centers ∩ D)), (f (x - (y : EuclideanSpace ℝ (Fin d)))).re =
      ∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)) (ℓ : P.lattice),
        (f ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) +
          (ℓ : EuclideanSpace ℝ (Fin d)))).re := by
  have : Finite (↑(P.centers ∩ D)) := finite_centers_inter_of_isBounded P D hD_isBounded hd
  let e : (↑(P.centers ∩ D) × P.lattice) ≃ P.centers :=
    centersInterProdEquiv (P := P) (D := D) hD_unique_covers
  have he_sub := centersInterProdEquiv_sub P hD_unique_covers
  rw [show (∑' x : P.centers, ∑' y : ↑(P.centers ∩ D), (f (x - (y : EuclideanSpace ℝ (Fin d)))).re)
        = ∑' (x : ↑(P.centers ∩ D)) (ℓ : P.lattice), ∑' y : ↑(P.centers ∩ D),
            (f ((e (x, ℓ) : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))).re from by
      rw [← (summable_prod_schwartz_re f P hD_unique_covers).tsum_prod]
      simpa [e] using (e.tsum_eq (f := fun x : P.centers =>
        ∑' y : ↑(P.centers ∩ D), (f (x - (y : EuclideanSpace ℝ (Fin d)))).re)).symm]
  refine tsum_congr fun x => ?_
  rw [tsum_lattice_tsum_centersInter_swap f P hD_unique_covers x]
  exact tsum_congr₂ fun b c => congrArg Complex.re (congrArg (⇑f) (he_sub x b c))

end


/-- Swap a constant-scaled doubly-finite sum past an infinite sum, given pointwise summability.
The infinite sum `∑' m, c * (a m * e x y m)` is pushed outside the finite `x, y` sums. -/
private lemma tsum_finset_finset_const_mul_swap {ι κ μ : Type*} [Finite ι] [Finite κ]
    (c : ℂ) (a : μ → ℂ) (e : ι → κ → μ → ℂ)
    (hSummable : ∀ x : ι, ∀ y : κ, Summable fun m : μ => c * a m * e x y m) :
    (∑' x : ι, ∑' y : κ, c * ∑' m : μ, a m * e x y m)
      = c * ∑' m : μ, a m * (∑' x : ι, ∑' y : κ, e x y m) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  simp only [tsum_fintype]
  simp_rw [← tsum_mul_left]
  simp_rw [show ∀ x : ι, (∑ y : κ, ∑' m : μ, c * (a m * e x y m))
        = ∑' m : μ, ∑ y : κ, c * (a m * e x y m) from fun x =>
    (Summable.tsum_finsetSum (fun y _ => by
      simpa [mul_assoc] using hSummable x y)).symm]
  rw [show (∑ x : ι, ∑' m : μ, ∑ y : κ, c * (a m * e x y m))
        = ∑' m : μ, ∑ x : ι, ∑ y : κ, c * (a m * e x y m) from
    (Summable.tsum_finsetSum (fun x _ =>
      summable_sum (f := fun (y : κ) (m : μ) => c * (a m * e x y m)) fun y _ => by
        simpa [mul_assoc] using hSummable x y)).symm]
  exact tsum_congr fun m => by simp_rw [← Finset.mul_sum]

/-- Summability on the dual lattice of `c * (𝓕 f m).re * exp(2πi⟪x - y, m⟫)`. -/
private lemma summable_const_mul_re_fourier_mul_exp {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (P : PeriodicPacking d) (c : ℂ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : dualLattice (d := d) P.lattice =>
      c * (((𝓕 f m).re : ℂ)) *
        exp (2 * π * I * ⟪x - y, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]) := by
  have hFNorm : Summable fun m : dualLattice (d := d) P.lattice =>
      ‖(𝓕 f) (m : EuclideanSpace ℝ (Fin d))‖ := by
    simpa using LPBound.LPBoundAux.summable_norm_comp_add_zlattice
      (Λ := dualLattice (d := d) P.lattice) (f := 𝓕 f)
      (a := (0 : EuclideanSpace ℝ (Fin d)))
  refine Summable.of_norm_bounded
    (g := fun m => ‖c‖ * ‖(𝓕 f) (m : EuclideanSpace ℝ (Fin d))‖)
    (by simpa [mul_assoc] using hFNorm.mul_left ‖c‖) fun m => by
    have hnexp : ‖exp (2 * π * I *
        ⟪x - y, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])‖ = (1 : ℝ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_exp_I_mul_ofReal (x := 2 * π *
          ⟪x - y, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]))
    simp only [norm_mul, hnexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    gcongr; exact abs_re_le_norm _

/-- Commute the finite `x,y` sums with the dual-lattice `m` sum in the Poisson summation
expression. We assume `𝓕 f` is real-valued so the result lives in real parts. -/
lemma calc_steps_swap_sums {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hRealFourier : ∀ x : EuclideanSpace ℝ (Fin d), (((𝓕 f) x).re : ℂ) = (𝓕 f) x)
    (P : PeriodicPacking d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_isBounded : Bornology.IsBounded D) (hd : 0 < d) :
    (∑' x : ↑(P.centers ∩ D),
        ∑' y : ↑(P.centers ∩ D),
          (1 / ZLattice.covolume P.lattice volume) *
            ∑' m : dualLattice (d := d) P.lattice,
              (𝓕 f m) *
                exp (2 * π * I *
                  ⟪(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)),
                    (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])).re
      =
      ((1 / ZLattice.covolume P.lattice volume) *
          ∑' m : dualLattice (d := d) P.lattice,
            (𝓕 f m).re *
              (∑' x : ↑(P.centers ∩ D),
                ∑' y : ↑(P.centers ∩ D),
                  exp (2 * π * I *
                    ⟪(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)),
                      (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]))).re := by
  have : Finite (↑(P.centers ∩ D)) := finite_centers_inter_of_isBounded P D hD_isBounded hd
  let : Fintype (↑(P.centers ∩ D)) := Fintype.ofFinite (↑(P.centers ∩ D))
  refine congrArg Complex.re ?_
  let c : ℂ := (1 / ZLattice.covolume P.lattice volume : ℂ)
  let a : dualLattice (d := d) P.lattice → ℂ := fun m => ((𝓕 f m).re : ℂ)
  let e : ↑(P.centers ∩ D) → ↑(P.centers ∩ D) →
      dualLattice (d := d) P.lattice → ℂ := fun x y m =>
    exp (2 * π * I * ⟪(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)),
      (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])
  have hFourierReal : ∀ m : dualLattice (d := d) P.lattice, (𝓕 f m) = a m := fun m => by
    simpa [a] using (hRealFourier (m : EuclideanSpace ℝ (Fin d))).symm
  have ha_re : ∀ m : dualLattice (d := d) P.lattice, ((a m).re : ℂ) = a m := fun m => by
    simp [a]
  simpa (config := { zeta := false }) [c, e, hFourierReal, ha_re] using
    tsum_finset_finset_const_mul_swap c a e fun x y =>
      summable_const_mul_re_fourier_mul_exp f P c x y

variable {d : ℕ} {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
variable {P : PeriodicPacking d} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- If `D` uniquely covers each orbit and `x + ℓ = y` for some lattice element `ℓ`, then `ℓ = 0`. -/
private lemma lattice_translate_eq_zero (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    {x y : ↑(P.centers ∩ D)} {ℓ : P.lattice}
    (hxy : (x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)) =
        (y : EuclideanSpace ℝ (Fin d))) : ℓ = 0 := by
  obtain ⟨_, -, hg0_unique⟩ := hD_unique_covers (y : EuclideanSpace ℝ (Fin d))
  have hy0 : (0 : P.lattice) +ᵥ (y : EuclideanSpace ℝ (Fin d)) ∈ D := by
    simpa [Submodule.vadd_def] using y.property.2
  have hyℓ : (-ℓ : P.lattice) +ᵥ (y : EuclideanSpace ℝ (Fin d)) ∈ D := by
    have hEq : ((-ℓ : P.lattice) : EuclideanSpace ℝ (Fin d)) + (y : EuclideanSpace ℝ (Fin d)) =
        (x : EuclideanSpace ℝ (Fin d)) := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (eq_sub_of_add_eq hxy).symm
    simpa [Submodule.vadd_def] using (hEq ▸ x.property.2 :
      ((-ℓ : P.lattice) : EuclideanSpace ℝ (Fin d)) + _ ∈ D)
  simpa using neg_eq_zero.mp ((hg0_unique (-ℓ) hyℓ).trans (hg0_unique 0 hy0).symm)

/-- If `x + ℓ ≠ y` as centers in `P`, then `f` evaluated on the shifted difference is `≤ 0`. -/
private lemma re_f_shifted_nonpos (hP : P.separation = 1)
    (hCohnElkies₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≥ 1 → (f x).re ≤ 0)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.centers) (hy : y ∈ P.centers) (ℓ : P.lattice)
    (hxℓy : x + (ℓ : EuclideanSpace ℝ (Fin d)) ≠ y) :
    (f (x - y + (ℓ : EuclideanSpace ℝ (Fin d)))).re ≤ 0 := by
  have hxℓ : x + (ℓ : EuclideanSpace ℝ (Fin d)) ∈ P.centers := by
    simpa [add_comm] using P.lattice_action ℓ.property hx
  have hdist : (1 : ℝ) ≤ dist (x + (ℓ : EuclideanSpace ℝ (Fin d))) y := by
    simpa [hP] using P.separated hxℓ hy hxℓy
  have hnorm : (1 : ℝ) ≤ ‖x + (ℓ : EuclideanSpace ℝ (Fin d)) - y‖ := by
    simpa [dist_eq_norm] using hdist
  have hle := hCohnElkies₁ _ (by simpa [ge_iff_le] using hnorm)
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hle

/-- Diagonal case `x = y` of `lattice_sum_re_le_ite`: the lattice sum at the origin equals
the `ℓ = 0` value plus a nonpositive tail. -/
private lemma lattice_sum_re_le_ite_diag (hP : P.separation = 1)
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (hCohnElkies₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≥ 1 → (f x).re ≤ 0)
    (x : ↑(P.centers ∩ D)) :
    (∑' ℓ : P.lattice, (f (ℓ : EuclideanSpace ℝ (Fin d))).re) ≤ (f 0).re := by
  have hs : Summable fun ℓ : P.lattice => (f (ℓ : EuclideanSpace ℝ (Fin d))).re := by
    simpa [zero_add] using
      LPBound.LPBoundSummability.summable_lattice_translate_re
        (Λ := P.lattice) (f := f) (a := (0 : EuclideanSpace ℝ (Fin d)))
  have htail : (∑' ℓ : P.lattice,
        ite (ℓ = (0 : P.lattice)) 0 (f (ℓ : EuclideanSpace ℝ (Fin d))).re) ≤ 0 := by
    refine tsum_nonpos fun ℓ => ?_
    by_cases hℓ : ℓ = 0
    · simp [hℓ]
    have hxℓ : (x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)) ≠
        (x : EuclideanSpace ℝ (Fin d)) :=
      fun h => hℓ (lattice_translate_eq_zero hD_unique_covers h)
    simpa [hℓ, sub_self, zero_add] using
      re_f_shifted_nonpos hP hCohnElkies₁ x.property.1 x.property.1 ℓ hxℓ
  simpa [hs.tsum_eq_add_tsum_ite (0 : P.lattice)] using add_le_add_left htail (f 0).re

lemma lattice_sum_re_le_ite (hP : P.separation = 1)
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (hCohnElkies₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≥ 1 → (f x).re ≤ 0)
    (x y : ↑(P.centers ∩ D)) :
    (∑' ℓ : P.lattice,
          (f ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) +
            (ℓ : EuclideanSpace ℝ (Fin d)))).re)
      ≤ ite (x = y) (f 0).re 0 := by
  by_cases hxy : x = y
  · subst hxy
    simpa [sub_self, zero_add] using
      lattice_sum_re_le_ite_diag (P := P) hP hD_unique_covers hCohnElkies₁ x
  · simp only [hxy, ↓reduceIte]
    refine tsum_nonpos fun ℓ => re_f_shifted_nonpos hP hCohnElkies₁
      x.property.1 y.property.1 ℓ (fun h => ?_)
    exact hxy (Subtype.ext (by simpa [lattice_translate_eq_zero hD_unique_covers h] using h))

end LPBound

variable {d : ℕ}
variable {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} (hne_zero : f ≠ 0)
variable (hReal : ∀ x : EuclideanSpace ℝ (Fin d), ↑(f x).re = (f x))
variable (hRealFourier : ∀ x : EuclideanSpace ℝ (Fin d), ↑(𝓕 f x).re = (𝓕 f x))
variable (hCohnElkies₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≥ 1 → (f x).re ≤ 0)
variable (hCohnElkies₂ : ∀ x : EuclideanSpace ℝ (Fin d), (𝓕 f x).re ≥ 0)

local notation "conj" => starRingEnd ℂ

theorem hIntegrable : MeasureTheory.Integrable (𝓕 ⇑f) :=
  (FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) f).integrable

include hReal hRealFourier hCohnElkies₂ hne_zero in
/-- **A Cohn–Elkies function is positive at the origin.** Let $f : \mathbb{R}^d \to \mathbb{C}$ be a
nonzero Schwartz function such that $f$ and its Fourier transform
$\hat f(\xi) = \int_{\mathbb{R}^d} f(x)\, e^{-2\pi i \langle x, \xi \rangle}\,dx$ take only real
values and $\hat f(\xi) \ge 0$ for every $\xi$. Then $f(0) > 0$. -/
public theorem re_apply_zero_pos_of_cohnElkies : 0 < (f 0).re := by
  refine lt_of_le_of_ne (show 0 ≤ (f 0).re by
    rw [← fourierInv_fourier_coe f, fourierInv_eq]
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, ← RCLike.re_eq_complex_re]
    rw [show RCLike.re (∫ (v : EuclideanSpace ℝ (Fin d)), 𝓕 (⇑f) v) =
        ∫ v : EuclideanSpace ℝ (Fin d), RCLike.re ((𝓕 f) v) from
      (integral_re hIntegrable).symm]
    exact integral_nonneg fun v ↦ by simpa using hCohnElkies₂ v) fun hf0re => hne_zero <|
    (ContinuousLinearEquiv.map_eq_zero_iff (FourierTransform.fourierCLE ℂ _)).1 ?_
  have hfun := (integral_eq_zero_iff_of_continuous_of_nonneg
    (Complex.continuous_re.comp (𝓕 f).continuous) hIntegrable.re hCohnElkies₂).1 (by
    rw [show (∫ v : EuclideanSpace ℝ (Fin d), (re ∘ 𝓕 ⇑f) v) =
        (∫ v : EuclideanSpace ℝ (Fin d), 𝓕 (⇑f) v).re by
      simpa using integral_re (f := fun v : EuclideanSpace ℝ (Fin d) => 𝓕 (⇑f) v) hIntegrable]
    simpa [fourierInv_eq, show f 0 = 0 by simpa [hf0re.symm] using (hReal 0).symm] using
      congrArg Complex.re (congrArg (· 0) (fourierInv_fourier_coe f)))
  ext x
  simpa [show (𝓕 f x).re = 0 by simpa [SchwartzMap.fourier_coe] using congrFun hfun x] using
    (hRealFourier x).symm

section Fundamental_Domain_Dependent

variable {P : PeriodicPacking d} (hP : P.separation = 1) [Nonempty P.centers]
variable {D : Set (EuclideanSpace ℝ (Fin d))} (hD_isBounded : IsBounded D)
variable (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)

omit [Nonempty ↑P.centers] in include hD_isBounded in
private lemma summable_fourier_mul_norm_exp_sq (hd : 0 < d) :
    Summable (fun m : ↥(dualLattice (d := d) P.lattice) =>
      (𝓕 ⇑f m).re * (norm (∑' x : ↑(P.centers ∩ D),
        exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2)) := by
  let : Fintype (↑(P.centers ∩ D)) :=
    @Fintype.ofFinite _ <| finite_centers_inter_of_isBounded P D hD_isBounded hd
  refine Summable.of_norm_bounded (g := fun m => ‖(𝓕 ⇑f) (m : EuclideanSpace ℝ (Fin d))‖ *
    ((Fintype.card (↑(P.centers ∩ D)) : ℝ) ^ 2)) ?_ fun m => ?_
  · simpa [SchwartzMap.fourier_coe] using
      (LPBound.LPBoundAux.summable_norm_comp_add_zlattice
        (Λ := dualLattice (d := d) P.lattice) (f := 𝓕 f)
        (a := (0 : EuclideanSpace ℝ (Fin d)))).mul_right _
  simp only [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]; gcongr
  · simpa [Real.norm_eq_abs] using abs_re_le_norm _
  · simpa [tsum_fintype, Complex.norm_exp, mul_re, mul_im, mul_assoc, mul_left_comm, mul_comm]
      using norm_sum_le (Finset.univ : Finset ↑(P.centers ∩ D)) fun x : ↑(P.centers ∩ D) =>
      exp (2 * π * I * ⟪(x : EuclideanSpace ℝ (Fin d)), (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])

omit hRealFourier in include hP hCohnElkies₁ hD_unique_covers in
/-- Bound `numReps * (f 0).re` by the double sum of `f` values via `lattice_sum_re_le_ite`. -/
private lemma numReps_mul_f_zero_ge_double_tsum (hd : 0 < d) :
    ↑(P.numReps' hd hD_isBounded) * (f 0).re ≥
      ∑' (x : P.centers) (y : ↑(P.centers ∩ D)), (f (x - ↑y)).re := by
  let : Fintype ↑(P.centers ∩ D) := P.fintypeCentersInter hd hD_isBounded
  classical
  simp_rw [LPBound.tsum_centers_eq_tsum_centersInter_centersInter_lattice
    (f := f) (P := P) (D := D) hD_isBounded hD_unique_covers hd, tsum_fintype]
  exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
    LPBound.lattice_sum_re_le_ite hP hD_unique_covers hCohnElkies₁ x i).trans
    (by simp [PeriodicPacking.numReps'])

omit [Nonempty ↑P.centers] in include hD_isBounded in
/-- Pull `Complex.re` outside the triply-nested centers/centers/lattice sum. -/
private lemma re_tsum_triple_centers_inter_lattice (hd : 0 < d) :
    (∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)) (ℓ : P.lattice),
        (f (↑x - ↑y + ↑ℓ : EuclideanSpace ℝ (Fin d))).re) =
      (∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)) (ℓ : P.lattice),
        f (↑x - ↑y + ↑ℓ : EuclideanSpace ℝ (Fin d))).re := by
  have : Finite ↑(P.centers ∩ D) := finite_centers_inter_of_isBounded P D hD_isBounded hd
  rw [re_tsum Summable.of_finite]
  exact tsum_congr fun x => by
    rw [re_tsum Summable.of_finite]; exact tsum_congr fun y => by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (re_tsum (LPBound.LPBoundSummability.summable_lattice_translate
          (Λ := P.lattice) (f := f) (a := (↑x - ↑y : EuclideanSpace ℝ (Fin d))))).symm

/-- `exp(-(2πi⟪x, m⟫)) = conj (exp(2πi⟪x, m⟫))`. -/
private lemma exp_neg_two_pi_I_inner_eq_conj {d : ℕ} (x m : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (⟪x, m⟫_[ℝ] : ℂ)))
      = conj (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪x, m⟫_[ℝ] : ℂ))) := by
  calc Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (⟪x, m⟫_[ℝ] : ℂ)))
      = Circle.exp (-2 * Real.pi * ⟪x, m⟫_[ℝ]) := by
        rw [Circle.coe_exp]; push_cast; ring_nf
    _ = conj (Circle.exp (2 * Real.pi * ⟪x, m⟫_[ℝ])) := by
        rw [mul_assoc, neg_mul, ← mul_assoc, ← Circle.coe_inv_eq_conj, Circle.exp_neg]
    _ = conj (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪x, m⟫_[ℝ] : ℂ))) := by
        rw [Circle.coe_exp]; apply congrArg conj; push_cast; ring_nf

/-- Reduce `((c * ∑' m, a m * (z * conj z)).re : ℂ) = ↑((c * ∑' m, a m * ‖z‖^2).re)`,
the final normSq-identity step in the LP-bound calculation. -/
private lemma re_mul_conj_eq_norm_sq_step {d : ℕ}
    (P : PeriodicPacking d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ((1 / ZLattice.covolume P.lattice volume) *
        ∑' m : dualLattice (d := d) P.lattice, (𝓕 f m).re *
          (∑' x : ↑(P.centers ∩ D),
            exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) *
          conj (∑' x : ↑(P.centers ∩ D),
            exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]))).re =
      (1 / ZLattice.covolume P.lattice volume) *
        ∑' m : dualLattice (d := d) P.lattice,
          (𝓕 ⇑f m).re * (norm (∑' x : ↑(P.centers ∩ D),
            exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2) := by
  rw [← ofReal_re (1 / ZLattice.covolume P.lattice volume *
    ∑' (m : ↥(LinearMap.BilinForm.dualSubmodule (innerₗ _) P.lattice)),
      (𝓕 ⇑f ↑m).re * norm (∑' (x : ↑(P.centers ∩ D)),
      cexp (2 * ↑π * I * ↑⟪(x : EuclideanSpace ℝ (Fin d)), ↑m⟫_[ℝ])) ^ 2)]
  congr 1; push_cast; congr! 3 with m
  rw [mul_assoc, mul_conj, Complex.normSq_eq_norm_sq]; norm_cast


include d f hP hRealFourier hCohnElkies₁ hD_unique_covers in
theorem calc_steps_part1 (hd : 0 < d) :
    ↑(P.numReps' hd hD_isBounded) * (f 0).re ≥
      (1 / ZLattice.covolume P.lattice volume) *
        ∑' m : dualLattice (d := d) P.lattice,
          (𝓕 ⇑f m).re *
            (norm (∑' x : ↑(P.centers ∩ D),
              exp (2 * π * I *
                ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2) := by
  calc ↑(P.numReps' hd hD_isBounded) * (f 0).re
  _ ≥ ∑' (x : P.centers) (y : ↑(P.centers ∩ D)), (f (x - ↑y)).re :=
        numReps_mul_f_zero_ge_double_tsum hCohnElkies₁ hP hD_isBounded hD_unique_covers hd
  _ = ∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)) (ℓ : P.lattice), (f (↑x - ↑y + ↑ℓ)).re :=
        LPBound.tsum_centers_eq_tsum_centersInter_centersInter_lattice f P
          hD_isBounded hD_unique_covers hd
  _ = (∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)) (ℓ : P.lattice),
      f (↑x - ↑y + ↑ℓ)).re := re_tsum_triple_centers_inter_lattice hD_isBounded hd
  _ = (∑' x : ↑(P.centers ∩ D),
      ∑' y : ↑(P.centers ∩ D), (1 / ZLattice.covolume P.lattice volume) *
      ∑' m : dualLattice (d := d) P.lattice, (𝓕 f m) *
      exp (2 * π * I * ⟪↑x - ↑y, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])).re := by
        congr! 5 with x y; exact poissonSummation_lattice P.lattice f _
  _ = ((1 / ZLattice.covolume P.lattice volume) *
      ∑' m : dualLattice (d := d) P.lattice,
      (𝓕 f m).re * (∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)),
      exp (2 * π * I * ⟪↑x - ↑y, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]))).re := by
        simpa using LPBound.calc_steps_swap_sums (f := f)
          (hRealFourier := hRealFourier) (P := P) (D := D) hD_isBounded hd
  _ = ((1 / ZLattice.covolume P.lattice volume) *
      ∑' m : dualLattice (d := d) P.lattice, (𝓕 f m).re * (
      ∑' (x : ↑(P.centers ∩ D)) (y : ↑(P.centers ∩ D)),
      exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]) *
      exp (2 * π * I * ⟪-↑y, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]))).re := by
        congr! 9 with m x y
        simp [sub_eq_neg_add, RCLike.wInner_neg_left, ofReal_neg, mul_neg,
          mul_comm, RCLike.wInner_add_left, ofReal_add, mul_add, Complex.exp_add]
  _ = ((1 / ZLattice.covolume P.lattice volume) *
      ∑' m : dualLattice (d := d) P.lattice,
      (𝓕 f m).re * (∑' x : ↑(P.centers ∩ D),
      exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) *
      (∑' y : ↑(P.centers ∩ D),
      exp (-(2 * π * I * ⟪↑y, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])))).re := by
        simp_rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
        congr! 9 with m x y; simp only [RCLike.wInner_neg_left, ofReal_neg, mul_neg]
  _ = ((1 / ZLattice.covolume P.lattice volume) *
      ∑' m : dualLattice (d := d) P.lattice, (𝓕 f m).re *
      (∑' x : ↑(P.centers ∩ D),
      exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) *
      conj (∑' x : ↑(P.centers ∩ D),
      exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]))).re := by
        simp_rw [conj_tsum]; congr! 7 with m x
        exact exp_neg_two_pi_I_inner_eq_conj _ _
  _ = (1 / ZLattice.covolume P.lattice volume) *
      ∑' m : dualLattice (d := d) P.lattice,
        (𝓕 ⇑f m).re * (norm (∑' x : ↑(P.centers ∩ D),
      exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2) :=
        re_mul_conj_eq_norm_sq_step P f

include d f hCohnElkies₂ in omit [Nonempty ↑P.centers] in
theorem calc_steps_part2 (hd : 0 < d) :
    (1 / ZLattice.covolume P.lattice volume) *
        ∑' m : dualLattice (d := d) P.lattice,
          (𝓕 ⇑f m).re *
            (norm (∑' x : ↑(P.centers ∩ D),
              exp (2 * π * I *
                ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2)
      ≥
      ↑(P.numReps' hd hD_isBounded) ^ 2 * (𝓕 f 0).re / ZLattice.covolume P.lattice volume := by
  calc (1 / ZLattice.covolume P.lattice volume) *
        ∑' m : dualLattice (d := d) P.lattice,
          (𝓕 ⇑f m).re *
            (norm (∑' x : ↑(P.centers ∩ D),
              exp (2 * π * I *
                ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2)
    _ = (1 / ZLattice.covolume P.lattice volume) * (
        (∑' (m : dualLattice (d := d) P.lattice),
          if m = (0 : ↥(dualLattice (d := d) P.lattice)) then 0
          else (𝓕 ⇑f m).re * (norm (∑' x : ↑(P.centers ∩ D),
        exp (2 * π * I * ⟪↑x, (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2)) +
        (𝓕 ⇑f (0 : EuclideanSpace ℝ (Fin d))).re *
        (norm (∑' x : ↑(P.centers ∩ D),
        exp (2 * π * I * ⟪↑x, (0 : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2)) :=
        congrArg ((1 / ZLattice.covolume P.lattice volume) * ·)
          ((Summable.tsum_eq_add_tsum_ite (summable_fourier_mul_norm_exp_sq (f := f) (P := P)
            (D := D) (hD_isBounded := hD_isBounded) hd) 0).trans (by ac_rfl))
    _ ≥ (1 / ZLattice.covolume P.lattice volume) * (𝓕 ⇑f (0 : EuclideanSpace ℝ (Fin d))).re *
        (norm (∑' x : ↑(P.centers ∩ D),
        exp (2 * π * I * ⟪↑x, (0 : EuclideanSpace ℝ (Fin d))⟫_[ℝ])) ^ 2) := by
        rw [ge_iff_le, ← tsub_nonpos, mul_assoc, ← mul_sub (1 / _) _ _]
        simpa using mul_nonneg (one_div_nonneg.mpr (ZLattice.covolume_pos P.lattice volume).le)
          (tsum_nonneg fun m => by
            by_cases hm : m = (0 : ↥(dualLattice (d := d) P.lattice))
            · simp [hm]
            · simpa [hm] using mul_nonneg
                (by simpa [SchwartzMap.fourier_coe] using
                  hCohnElkies₂ (m : EuclideanSpace ℝ (Fin d)))
                (sq_nonneg (norm (∑' x : ↑(P.centers ∩ D),
                  exp (2 * π * I * ⟪(x : EuclideanSpace ℝ (Fin d)),
                    (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ])))))
    _ = (1 / ZLattice.covolume P.lattice volume) * (𝓕 ⇑f (0 : EuclideanSpace ℝ (Fin d))).re *
        ↑(P.numReps' hd hD_isBounded) ^ 2 := by
        let := P.fintypeCentersInter hd hD_isBounded
        simp [PeriodicPacking.numReps']
    _ = ↑(P.numReps' hd hD_isBounded) ^ 2 * (𝓕 f 0).re / ZLattice.covolume P.lattice volume := by
      simp [div_eq_mul_inv, mul_left_comm, mul_comm,
        show 𝓕 (⇑f) (0 : EuclideanSpace ℝ (Fin d)) = 𝓕 f 0 from rfl]

omit [Nonempty ↑P.centers] in include hne_zero hReal hRealFourier hCohnElkies₂ in
/-- Degenerate case of the LP bound when `𝓕 f 0 = 0`: the right-hand side is `∞`. -/
private lemma density_le_of_𝓕_zero (h𝓕f : 𝓕 f 0 = 0) :
    ENat.toENNReal (P.numReps : ENat) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) /
        (ZLattice.covolume P.lattice volume).toNNReal ≤
      (f 0).re.toNNReal / (𝓕 f 0).re.toNNReal *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  have vol_ne_zero : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ≠ 0 :=
    (Metric.measure_ball_pos (μ := volume) _ one_half_pos).ne'
  rw [h𝓕f, zero_re, toNNReal_zero, ENNReal.coe_zero,
    ENNReal.div_zero (ENNReal.coe_ne_zero.mpr (toNNReal_pos.mpr
      (re_apply_zero_pos_of_cohnElkies hne_zero hReal hRealFourier hCohnElkies₂)).ne'),
    ENNReal.top_mul vol_ne_zero]
  exact le_top

omit [Nonempty ↑P.centers] in include hRealFourier hCohnElkies₂ in
/-- Cast the real-valued LP inequality `numReps² * (𝓕 f 0).re / covolume ≤ numReps * (f 0).re`
to the ENNReal density bound, given `𝓕 f 0 ≠ 0`. -/
private lemma density_le_of_hCalc_of_ne_zero
    (hcov_pos : 0 < ZLattice.covolume P.lattice volume)
    [Nonempty (Quotient (AddAction.orbitRel ↥P.lattice ↑P.centers))]
    (h𝓕f : 𝓕 f 0 ≠ 0)
    (hCalc : (P.numReps : ℝ) ^ 2 * (𝓕 f 0).re / ZLattice.covolume P.lattice volume ≤
      (P.numReps : ℝ) * (f 0).re) :
    ENat.toENNReal (P.numReps : ENat) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) /
        (ZLattice.covolume P.lattice volume).toNNReal ≤
      (f 0).re.toNNReal / (𝓕 f 0).re.toNNReal *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  have vol_ne_zero : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ≠ 0 :=
    (Metric.measure_ball_pos (μ := volume) _ one_half_pos).ne'
  have hfouaux₁ : ((𝓕 f 0).re.toNNReal : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.mpr <| by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact lt_of_le_of_ne (hCohnElkies₂ 0) fun heq => h𝓕f <|
      Complex.ext heq.symm (by simpa [eq_comm] using congrArg Complex.im (hRealFourier 0))
  rw [ENat.toENNReal_coe, mul_div_assoc, div_eq_mul_inv (volume _), mul_comm (volume _),
    ← mul_assoc, ENNReal.mul_le_mul_iff_left vol_ne_zero measure_ball_lt_top.ne,
    ← ENNReal.mul_le_mul_iff_left hfouaux₁ ENNReal.coe_ne_top,
    div_eq_mul_inv ((f 0).re.toNNReal : ENNReal) _, mul_assoc ((f 0).re.toNNReal : ENNReal) _ _,
    ENNReal.inv_mul_cancel hfouaux₁ ENNReal.coe_ne_top, mul_one, mul_assoc,
    ← ENNReal.div_eq_inv_mul, ← ENNReal.mul_le_mul_iff_right
      (by simpa [ENat.toENNReal_coe, PeriodicPacking.numReps] using
          (Nat.card_pos (α := Quotient (AddAction.orbitRel ↥P.lattice ↑P.centers))).ne' :
        ENat.toENNReal (P.numReps : ENat) ≠ 0)
      (Ne.symm (ne_of_beq_false rfl) : ENat.toENNReal (P.numReps : ENat) ≠ ⊤),
    ENat.toENNReal_coe, ← mul_assoc, ← pow_two, ← mul_div_assoc,
    show (P.numReps : ENNReal) * ↑(f 0).re.toNNReal = (P.numReps * (f 0).re).toNNReal by
      simp [Real.toNNReal_mul (Nat.cast_nonneg _)],
    show (P.numReps : ENNReal) ^ 2 * ((𝓕 f 0).re.toNNReal : ENNReal) /
        ((ZLattice.covolume P.lattice volume).toNNReal : ENNReal) =
        ((P.numReps) ^ 2 * (𝓕 f 0).re / ZLattice.covolume P.lattice volume).toNNReal by
      simp only [div_eq_mul_inv, ← ENNReal.coe_inv (Real.toNNReal_pos.mpr hcov_pos).ne',
        Real.toNNReal_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hCohnElkies₂ 0))
          (inv_nonneg.mpr hcov_pos.le))]
      norm_cast
      rw [Real.toNNReal_of_nonneg (hCohnElkies₂ 0), Real.toNNReal_of_nonneg hcov_pos.le]; rfl,
    ENNReal.coe_le_coe]
  exact Real.toNNReal_le_toNNReal hCalc

include d f hne_zero hReal hRealFourier hCohnElkies₁ hCohnElkies₂ P hP D hD_isBounded
  hD_unique_covers

/-- The Cohn–Elkies bound for a periodic packing of separation one with nonempty center set, given
a bounded set `D` meeting every lattice orbit in exactly one point. -/
private theorem upperDensity_le_cohnElkies_of_isBounded (hd : 0 < d) :
    P.upperDensity ≤ (f 0).re.toNNReal / (𝓕 f 0).re.toNNReal *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  have : Fact (0 < d) := ⟨hd⟩
  rw [P.upperDensity_eq' hd]
  suffices hCalc : (P.numReps' hd hD_isBounded) * (f 0).re ≥
    (P.numReps' hd hD_isBounded)^2 * (𝓕 f 0).re / ZLattice.covolume P.lattice volume by
    rw [hP]; rw [ge_iff_le] at hCalc
    rcases eq_or_ne (𝓕 f 0) 0 with h𝓕f | h𝓕f
    · exact density_le_of_𝓕_zero (P := P) hne_zero hReal hRealFourier hCohnElkies₂ h𝓕f
    rw [← PeriodicPacking.numReps_eq_numReps' (S := P) Fact.out hD_isBounded
      hD_unique_covers] at hCalc
    have : Nonempty (Quotient (AddAction.orbitRel ↥P.lattice ↑P.centers)) :=
      (nonempty_quotient_iff _).2 ‹_›
    exact density_le_of_hCalc_of_ne_zero (P := P) hRealFourier hCohnElkies₂
      (ZLattice.covolume_pos P.lattice volume) h𝓕f hCalc
  exact ge_trans (calc_steps_part1 (P := P) (D := D) hRealFourier hCohnElkies₁ hP hD_isBounded
    hD_unique_covers hd) (calc_steps_part2 (P := P) (D := D) (hCohnElkies₂ := hCohnElkies₂)
      hD_isBounded hd)

end Fundamental_Domain_Dependent

include d f hne_zero hReal hRealFourier hCohnElkies₁ hCohnElkies₂

/-- **The Cohn–Elkies bound for one periodic packing.** Let $d \ge 1$ and let
$f : \mathbb{R}^d \to \mathbb{C}$ be a nonzero Schwartz function such that $f$ and its Fourier
transform $\hat f(\xi) = \int_{\mathbb{R}^d} f(x)\, e^{-2\pi i \langle x, \xi \rangle}\,dx$ take
only real values, $f(x) \le 0$ whenever $\lVert x \rVert \ge 1$, and $\hat f(\xi) \ge 0$ for every
$\xi$. Then every periodic packing $P$ in $\mathbb{R}^d$ of separation $1$ has upper density

$$
\overline{\delta}(P) \le \frac{f(0)}{\hat f(0)} \operatorname{vol}\big(B(0, 1/2)\big),
$$

where $B(0, 1/2)$ is the open ball of radius $1/2$ about the origin, $\operatorname{vol}$ is
Lebesgue measure, and the quotient of the nonnegative reals $f(0)$ and $\hat f(0)$ is taken in
$[0, \infty]$, so it is $\infty$ when $\hat f(0) = 0$ (since $f(0) > 0$,
`re_apply_zero_pos_of_cohnElkies`). -/
public theorem upperDensity_le_cohnElkies {P : PeriodicPacking d} (hP : P.separation = 1)
    (hd : 0 < d) :
    P.upperDensity ≤ (f 0).re.toNNReal / (𝓕 f 0).re.toNNReal *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  rcases isEmpty_or_nonempty ↑P.centers with _ | _
  · simp [P.upperDensity_of_centers_empty hd]
  exact upperDensity_le_cohnElkies_of_isBounded hne_zero hReal hRealFourier hCohnElkies₁
    hCohnElkies₂ hP (ZSpan.fundamentalDomain_isBounded _)
    (PeriodicPacking.unique_covers_fundamentalDomain (S := P)
      (((ZLattice.module_free ℝ P.lattice).chooseBasis).reindex
        (MathlibExt.EuclideanLattice.latticeBasisIndexEquiv P.lattice))) hd

/-- **The Cohn–Elkies linear programming bound.** Let $d \ge 1$ and let
$f : \mathbb{R}^d \to \mathbb{C}$ be a nonzero Schwartz function such that $f$ and its Fourier
transform $\hat f(\xi) = \int_{\mathbb{R}^d} f(x)\, e^{-2\pi i \langle x, \xi \rangle}\,dx$ take
only real values, $f(x) \le 0$ whenever $\lVert x \rVert \ge 1$, and $\hat f(\xi) \ge 0$ for every
$\xi$. Then the sphere-packing constant $\rho_d$ of $\mathbb{R}^d$ (`euclideanPackingDensity d`)
satisfies

$$
\rho_d \le \frac{f(0)}{\hat f(0)} \operatorname{vol}\big(B(0, 1/2)\big),
$$

where $B(0, 1/2)$ is the open ball of radius $1/2$ about the origin, $\operatorname{vol}$ is
Lebesgue measure, and the quotient of the nonnegative reals $f(0)$ and $\hat f(0)$ is taken in
$[0, \infty]$, so it is $\infty$ when $\hat f(0) = 0$ (since $f(0) > 0$,
`re_apply_zero_pos_of_cohnElkies`).

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. (2) 157
(2003), no. 2, 689–714, Theorem 3.1. -/
public theorem euclideanPackingDensity_le_cohnElkies (hd : 0 < d) : euclideanPackingDensity d ≤
    (f 0).re.toNNReal / (𝓕 ⇑f 0).re.toNNReal *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  rw [← periodicPackingDensity_eq_euclideanPackingDensity hd,
    periodicPackingDensity_eq_iSup_separation_eq_one (d := d)]
  exact iSup_le fun P => iSup_le fun hP =>
    upperDensity_le_cohnElkies hne_zero hReal hRealFourier hCohnElkies₁ hCohnElkies₂ hP hd

end MathlibExt.Geometry.SpherePacking

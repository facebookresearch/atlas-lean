/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Bases.ConeRadialBall
import Mathlib.Tactic

/-! # Continuity of the inverse radial map at the ball center -/
noncomputable section
open Set Filter Function Metric Topology
universe u
namespace ConeApex
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
local notation "Sph" T:arg => (sphere (0 : T) 1)
local notation "Disk" T:arg => (closedBall (0 : T) 1)
local notation "SphereCone" T:arg => TopCat.cone (TopCat.of (Sph T))
local notation "apex" T:arg => TopCat.conePoint (TopCat.of T) PUnit.unit
local instance : Nonempty (Sph E) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
private lemma compact_cone [CompactSpace (Sph E)] : CompactSpace (SphereCone E) :=
  Function.Surjective.compactSpace mark_quotient.continuous mark_quotient.surjective

/-- **A countable base at the sphere-cone apex detects finite dimension.**
A nonzero real normed space is finite-dimensional if and only if the apex of the
ordinary cone on its unit sphere has a countable neighborhood base.

Source: Derived here for the quotient cone in A. Hatcher, *Algebraic Topology*, author's
online edition, Ch. 0, p. 9 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem dimension_iff_apex :
    FiniteDimensional ℝ E ↔ (𝓝 (apex (Sph E))).IsCountablyGenerated := by
  rw [countable_apex_iff]; constructor
  · intro h; exact isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  · intro h; have := compact_cone (E := E)
    have hb := Function.Surjective.compactSpace (radial (E := E)).continuous
      radial_bijective.surjective
    exact FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one
      (isCompact_iff_compactSpace.mpr hb)

/-- **When the radial map from a sphere cone to its closed ball is a homeomorphism.**
For a nonzero real normed space, the radial comparison from the quotient cone on its
unit sphere to its closed unit ball with the norm topology is a homeomorphism precisely
in finite dimension.

Source: Derived here for the quotient cone in A. Hatcher, *Algebraic Topology*, author's
online edition, Ch. 0, p. 9 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem radial_homeomorph_iff : IsHomeomorph (radial (E := E)) ↔ FiniteDimensional ℝ E := by
  constructor
  · intro h; apply dimension_iff_apex.mpr
    rw [h.isEmbedding.isInducing.nhds_eq_comap]; infer_instance
  · intro h; have := compact_cone (E := E)
    exact isHomeomorph_iff_continuous_bijective.mpr ⟨radial.continuous, radial_bijective⟩

private def complementHeight : C(Disk E, unitInterval) := ⟨fun y ↦
  ⟨1 - ‖y.val‖, sub_nonneg.mpr (mem_closedBall_zero_iff.mp y.property),
    by linarith [norm_nonneg y.val]⟩,
    (continuous_const.sub continuous_subtype_val.norm).subtype_mk _⟩

public theorem polar_nonzero (y : Disk E) (h : y.val ≠ 0) : polar y =
    mark ((homeomorphUnitSphereProd E ⟨y.val, h⟩).1)
      ⟨1 - ‖y.val‖, sub_nonneg.mpr (mem_closedBall_zero_iff.mp y.property),
        by linarith [norm_nonneg y.val]⟩ := by
  apply radial_bijective.injective; rw [radial_polar]; apply Subtype.ext; rw [radial_mark]
  change y.val = (1 - (1 - ‖y.val‖)) • _; rw [sub_sub_cancel]; symm
  have eq := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply ⟨y.val, h⟩)
  simpa only [homeomorphUnitSphereProd_symm_apply_coe,
    homeomorphUnitSphereProd_apply_snd_coe] using eq

/-- **The exact continuity locus of the inverse sphere-cone coordinates.**
In the closed unit ball of a nonzero real normed space, the inverse radial map to the
sphere cone is continuous at a given point if and only if the point is nonzero or the
space is finite-dimensional.

Source: Derived here for the quotient cone in A. Hatcher, *Algebraic Topology*, author's
online edition, Ch. 0, p. 9 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem polar_continuousAt (y : Disk E) : ContinuousAt (polar (E := E)) y ↔
    y.val ≠ 0 ∨ FiniteDimensional ℝ E := by
  constructor
  · intro ci; by_cases hz : y.val = 0
    · right; apply dimension_iff_apex.mpr
      obtain rfl : y = radial (apex (Sph E)) := Subtype.ext (hz.trans radial_apex.symm)
      have hi : map polar (𝓝 (radial (apex (Sph E)))) ≤ 𝓝 (apex (Sph E)) := by
        simpa only [ContinuousAt, Tendsto, polar_radial] using ci
      have id : (polar (E := E)) ∘ radial = _root_.id := funext polar_radial
      -- The two maps identify the center and apex filters if the inverse is continuous there.
      have low := map_mono (m := polar) (radial.continuous.continuousAt (x := apex (Sph E)))
      rw [map_map, id, map_id] at low
      rw [← le_antisymm hi low]; infer_instance
    · exact Or.inl hz
  · rintro (hy | dim)
    · let U := {y : Disk E | y.val ≠ 0}
      have emb : Continuous (fun q : U ↦ (⟨q.val.val, q.property⟩ : ({0}ᶜ : Set E))) :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have c := mark_quotient.continuous.comp
        ((continuous_fst.comp ((homeomorphUnitSphereProd E).continuous.comp emb)).prodMk
        (complementHeight.continuous.comp continuous_subtype_val))
      have hcOn : ContinuousOn (polar (E := E)) U := continuousOn_iff_continuous_domRestrict.mpr
        (c.congr (fun q ↦ (polar_nonzero q.val q.property).symm))
      exact hcOn.continuousAt ((isOpen_ne_fun continuous_subtype_val continuous_const).mem_nhds hy)
    · have h := radial_homeomorph_iff.mpr dim
      obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.mp h
      have eq : (polar (E := E)) = (e.symm : Disk E → SphereCone E) := by
        funext z; apply e.injective; rw [e.apply_symm_apply]; exact he ▸ radial_polar z
      rw [eq]; exact e.symm.continuous.continuousAt

end ConeApex
end

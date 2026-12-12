/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.Homology

/-!
# The filtration by finite cyclic subgroups on telescope homology
-/

public noncomputable section
open CategoryTheory Limits
namespace CappedTelescope

variable {n p : ℕ} [NeZero p] (g : TopCat.sphere.{0} n ⟶ TopCat.sphere n) (hn : n ≠ 0)
variable (deg : (H n).map g = p • 𝟙 _)

lemma leg_read (i : ℕ) (x : ↥((sc g i).homology Z n)) :
    (phaseIso g hn deg).hom ((hom n).map (leg g i) x) =
      angle p i ((atStage g hn (NeZero.ne p) deg i).symm x) := by
  obtain ⟨v, rfl⟩ := (atStage g hn (NeZero.ne p) deg i).surjective x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective v
  apply Subtype.ext; rw [AddEquiv.symm_apply_apply, angle_int]; exact phaseIso_read ..

private lemma angle_range (i : ℕ) (z : Phase p) : z ∈ (angle p i).range ↔ p ^ i • z = 0 := by
  constructor
  · rintro ⟨v, rfl⟩; rw [← map_nsmul, ZModModule.char_nsmul_eq_zero (p ^ i) v, map_zero]
  · intro h
    obtain ⟨a, -, ha⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (pow_pos (NeZero.pos p) i)).mp
      (congrArg Subtype.val h : p ^ i • z.val = 0)
    refine ⟨a, Subtype.ext ?_⟩; change ZMod.toAddCircle _ = _
    rw [ZMod.toAddCircle_natCast]; simpa using ha

include hn deg in
/-- **The stage images are precisely the classes annihilated by the stage orders.**
For the capped simplicial telescope of a degree-$p$ self-map of a positive-dimensional sphere,
with $p>0$, the map from the $i$th capped stage on integral homology in the sphere dimension
is injective. Its image in the full telescope is exactly the subgroup killed by $p^i$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the inclusions at a prime.
The annihilator characterization in the simplicial model for all positive $p$ is derived here. -/
theorem stage_image (i : ℕ) : Function.Injective ((hom n).map (leg g i)) ∧
    ∀ x : ↥((model g).homology Z n), x ∈ ((hom n).map (leg g i)).hom.range ↔ p ^ i • x = 0 := by
  let e := (phaseIso g hn deg).addCommGroupIsoToAddEquiv
  let a := atStage g hn (NeZero.ne p) deg i
  let u := ((hom n).map (leg g i)).hom
  have rd (z) : e (u z) = angle p i (a.symm z) := leg_read g hn deg i z
  constructor
  · intro x y h; apply a.symm.injective; apply angle_injective p i
    exact (rd x).symm.trans ((congrArg e h).trans (rd y))
  · intro x
    have he : x ∈ u.range ↔ e x ∈ (angle p i).range := by
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨a.symm v, (rd v).symm⟩
      · rintro ⟨v, hv⟩; refine ⟨a v, e.injective ?_⟩
        exact (rd (a v)).trans ((congrArg (angle p i) (a.symm_apply_apply v)).trans hv)
    rw [he, angle_range, ← map_nsmul, map_eq_zero_iff _ e.injective]

end CappedTelescope

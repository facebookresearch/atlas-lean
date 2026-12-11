/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Equiv
public import MathlibExt.Topology.Category.TopCat.PushoutComplement
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.CompactOpen

/-!
# An open neighborhood of the old stage after attaching a disk

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, pp. 5–7, and §2.1, p. 114 (good pairs and CW pairs);
  §2.2, proof of Lemma 2.34(a), p. 137. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Topology Set Function Metric
open scoped unitInterval

namespace AlgebraicTopology.DiskAttachment

variable {d : ℕ} {X Y : TopCat.{0}} {a : TopCat.diskBoundary d ⟶ X}
  {r : X ⟶ Y} {c : TopCat.disk d ⟶ Y}
private abbrev rho (x : TopCat.disk.{0} d) := ‖x.down.val‖

private abbrev Disk (d : ℕ) := TopCat.disk.{0} d
private abbrev Boundary (d : ℕ) := TopCat.diskBoundary.{0} d

private lemma norm_le (x : Disk d) : rho x ≤ 1 := mem_closedBall_zero_iff.mp x.down.property
private lemma norm_boundary (b : Boundary d) : rho (TopCat.diskBoundaryInclusion d b) = 1 :=
  mem_sphere_zero_iff_norm.mp b.down.property

-- Divide by a positive radius between the old radius and 1. At the final time this
-- sends the open outer shell to the sphere without ever moving the center discontinuously.
private def den (t : I) (x : Disk d) : ℝ := max (1 - t.val / 2) (rho x)
private lemma den_pos (t : I) (x : Disk d) : 0 < den t x :=
  lt_of_lt_of_le (by linarith [t.property.2] : 0 < 1 - t.val / 2) (le_max_left ..)
private lemma den_le (t : I) (x : Disk d) : den t x ≤ 1 :=
  max_le (by linarith [t.property.1]) (norm_le x)

private def stretch (t : I) (x : Disk d) : Disk d := .up ⟨(den t x)⁻¹ • x.down.val, by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (den_pos t x),
    inv_mul_le_iff₀ (den_pos t x), mul_one]
  exact le_max_right ..⟩

private lemma stretch_zero (x : Disk d) : stretch 0 x = x := by
  apply ULift.ext; apply Subtype.ext
  change (max (1 - (0 : ℝ) / 2) (rho x))⁻¹ • x.down.val = x.down.val
  simp [max_eq_left (norm_le x)]

private lemma stretch_boundary (t : I) (b : Boundary d) :
    stretch t (TopCat.diskBoundaryInclusion d b) = TopCat.diskBoundaryInclusion d b := by
  apply ULift.ext; apply Subtype.ext
  change (max (1 - t.val / 2) (rho (TopCat.diskBoundaryInclusion d b)))⁻¹ • _ = _
  rw [norm_boundary, max_eq_right (by linarith [t.property.1])]; simp

private lemma norm_stretch (t : I) (x : Disk d) : rho (stretch t x) = (den t x)⁻¹ * rho x := by
  change ‖(den t x)⁻¹ • x.down.val‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (den_pos t x)]

private lemma stretch_stays (t : I) (x : Disk d) (hx : 1 / 2 < rho x) :
    1 / 2 < rho (stretch t x) := by
  rw [norm_stretch, lt_inv_mul_iff₀ (den_pos t x)]
  nlinarith [den_le t x]

private lemma stretch_finishes (x : Disk d) (hx : 1 / 2 < rho x) :
    stretch 1 x ∈ range (TopCat.diskBoundaryInclusion.{0} d) := by
  have h : den 1 x = rho x := by
    change max (1 - (1 : ℝ) / 2) _ = _; exact max_eq_right (by linarith)
  have e : rho (stretch 1 x) = 1 := by rw [norm_stretch, h, inv_mul_cancel₀ (by linarith)]
  exact ⟨.up ⟨_, mem_sphere_zero_iff_norm.mpr e⟩, rfl⟩

private lemma continuous_stretch : Continuous (fun p : Disk d × I => stretch p.2 p.1) := by
  have hv : Continuous (fun p : Disk d × I => p.1.down.val) :=
    continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)
  have ht : Continuous (fun p : Disk d × I => p.2.val) := continuous_subtype_val.comp continuous_snd
  have h : Continuous (fun p : Disk d × I => den p.2 p.1) :=
    (continuous_const.sub (ht.div_const 2)).max hv.norm
  exact continuous_uliftUp.comp ((h.inv₀ (fun p => (den_pos p.2 p.1).ne')).smul hv |>.subtype_mk _)

variable (sq : IsPushout a (TopCat.diskBoundaryInclusion.{0} d) r c)

private def radius : Y ⟶ TopCat.of ℝ :=
  sq.desc (TopCat.const 1) (TopCat.ofHom ⟨rho, continuous_norm.comp
    (continuous_subtype_val.comp continuous_uliftDown)⟩) (by ext b; exact (norm_boundary b).symm)

private lemma radius_left (x : X) : radius sq (r x) = 1 :=
  ConcreteCategory.congr_hom (sq.inl_desc ..) x
private lemma radius_right (x : TopCat.disk.{0} d) : radius sq (c x) = rho x :=
  ConcreteCategory.congr_hom (sq.inr_desc ..) x

/-- **An open outer-shell neighborhood after attaching a disk.**
In a pushout attaching a closed unit $d$-disk to a space $X$ along its boundary, take the
old stage together with the image of the part of the disk of norm greater than $1/2$.
Membership pulls back to every point of $X$ and precisely that outer shell of the disk.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, proof of Lemma 2.34(a), p. 137, for the good-pair step
of the cellular calculation. The radius and the explicit neighborhood are chosen here. -/
def neighborhood : Set Y := (radius sq) ⁻¹' Ioi (1 / 2)

lemma isOpen_neighborhood : IsOpen (neighborhood sq) :=
  isOpen_Ioi.preimage (radius sq).hom.continuous
lemma old_mem_neighborhood (x : X) : r x ∈ neighborhood sq := by
  change 1 / 2 < radius sq (r x); rw [radius_left]; norm_num
lemma disk_mem_neighborhood (x : TopCat.disk.{0} d) :
    c x ∈ neighborhood sq ↔ 1 / 2 < ‖x.down.val‖ := by
  change 1 / 2 < radius sq (c x) ↔ _; rw [radius_right]

private def constantPath (r : X ⟶ Y) : X ⟶ TopCat.of C(I, Y) := TopCat.ofHom
  ⟨fun x => ContinuousMap.const I (r x), ContinuousMap.continuous_const'.comp r.hom.continuous⟩
private def stretchPath (c : TopCat.disk.{0} d ⟶ Y) : TopCat.disk.{0} d ⟶ TopCat.of C(I, Y) :=
  TopCat.ofHom (ContinuousMap.curry
    (⟨fun p => c (stretch p.2 p.1), c.hom.continuous.comp continuous_stretch⟩ :
      C(TopCat.disk d × I, Y)))

include sq in
private lemma compat : a ≫ constantPath r = TopCat.diskBoundaryInclusion d ≫ stretchPath c := by
  ext b t; change r (a b) = c (stretch t (TopCat.diskBoundaryInclusion d b)); rw [stretch_boundary]
  exact ConcreteCategory.congr_hom sq.w b

private def trajectories := sq.desc (constantPath r) (stretchPath c) (compat sq)

private lemma paths_left (x : X) (t : I) : trajectories sq (r x) t = r x := by
  have h := ConcreteCategory.congr_hom (sq.inl_desc (constantPath r) (stretchPath c) (compat sq)) x
  exact congrArg (fun g : C(I, Y) => g t) h
private lemma paths_right (x : TopCat.disk.{0} d) (t : I) :
    trajectories sq (c x) t = c (stretch t x) := by
  have h := ConcreteCategory.congr_hom (sq.inr_desc (constantPath r) (stretchPath c) (compat sq)) x
  exact congrArg (fun g : C(I, Y) => g t) h

include sq in
private lemma covers (y : Y) : (∃ x, r x = y) ∨ ∃ x, c x = y :=
  Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) y

private lemma starts (y : Y) : trajectories sq y 0 = y := by
  rcases covers sq y with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact paths_left sq x 0
  · rw [paths_right, stretch_zero]

private lemma stays (y : neighborhood sq) (t : I) : trajectories sq y.val t ∈ neighborhood sq := by
  rcases covers sq y.val with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [← hx, paths_left]; exact old_mem_neighborhood sq x
  · rw [← hx, paths_right]; apply (disk_mem_neighborhood ..).mpr
    exact stretch_stays t x ((disk_mem_neighborhood sq x).mp (hx.symm ▸ y.property))

private lemma finishes (y : neighborhood sq) : trajectories sq y.val 1 ∈ range r := by
  rcases covers sq y.val with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [← hx, paths_left]; exact mem_range_self x
  · obtain ⟨b, hb⟩ := stretch_finishes x ((disk_mem_neighborhood sq x).mp (hx.symm ▸ y.property))
    rw [← hx, paths_right, ← hb]; exact ⟨a b, ConcreteCategory.congr_hom sq.w b⟩

include sq in
/-- **The old stage has closed image after attaching a disk.**
In the pushout of a disk-boundary inclusion along any attaching map, the image of the
old stage is closed. No Hausdorff assumption on either space is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, pp. 5–7, for the attachment construction. Closedness
of the old-stage image for an arbitrary attaching space is derived here. -/
lemma isClosed_oldStage : IsClosed (range r) := by
  have e : range r = (radius sq) ⁻¹' ({1} : Set ℝ) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact radius_left sq x
    · intro hy; rcases covers sq y with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact mem_range_self x
      · have h : rho x = 1 := (radius_right sq x).symm.trans hy
        let b : TopCat.diskBoundary.{0} d := .up ⟨x.down.val, mem_sphere_zero_iff_norm.mpr h⟩
        exact ⟨a b, ConcreteCategory.congr_hom sq.w b⟩
  rw [e]; exact isClosed_singleton.preimage (radius sq).hom.continuous

-- Keep the inclusion, not just an unspecified homotopy equivalence between these spaces.
abbrev oldInclusion : C(X, neighborhood sq) := ⟨fun x => ⟨r x, old_mem_neighborhood sq x⟩,
  r.hom.continuous.subtype_mk _⟩

private def shellPaths : C(I × neighborhood sq, neighborhood sq) :=
  ⟨fun p => ⟨trajectories sq p.2.val p.1, stays sq p.2 p.1⟩,
    (continuous_eval.comp (((trajectories sq).hom.continuous.comp
      (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)).subtype_mk _⟩

/-- **A strong deformation of the attaching neighborhood onto the old stage.**
In a single disk attachment, the open outer-shell neighborhood admits a continuous
deformation starting at its identity. It fixes every point of the old stage at all times
and finishes in that stage. This formulation concerns the image of the old stage and does
not require it to be nonempty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, p. 114, and §2.2, p. 137, for the good-pair property in the
CW setting. The explicit neighborhood and deformation for this pushout are derived here. -/
theorem exists_deformation : ∃ H : C(I × neighborhood sq, neighborhood sq),
    (∀ z, H (0, z) = z) ∧ (∀ x t, H (t, oldInclusion sq x) = oldInclusion sq x) ∧
      ∀ z, (H (1, z)).val ∈ range r :=
  ⟨shellPaths sq, fun z => Subtype.ext (starts sq z.val),
    fun x t => Subtype.ext (paths_left sq x t), finishes sq⟩

/-- **The old stage retracts from the outer shell.**
If the old stage embeds in a space obtained by attaching a unit disk, its inclusion into
the open outer-shell neighborhood is a homotopy equivalence. Its forward map is the old-stage
inclusion, not an unspecified equivalence of the two spaces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, pp. 5–7, for disk attachments, and §2.2, p. 137, for
successive CW skeleta forming a good pair. This particular radial deformation is derived here. -/
def oldEquiv (hr : IsEmbedding r) : ContinuousMap.HomotopyEquiv X (neighborhood sq) := by
  let rep : C(neighborhood sq, range r) := ⟨fun y => ⟨trajectories sq y.val 1, finishes sq y⟩,
    ((continuous_eval_const (1 : I)).comp ((trajectories sq).hom.continuous.comp
      continuous_subtype_val)).subtype_mk _⟩
  let ret : C(neighborhood sq, X) := (ContinuousMap.ofClass hr.toHomeomorph.symm).comp rep
  have eq (y : neighborhood sq) : r (ret y) = trajectories sq y.val 1 :=
    congrArg Subtype.val (hr.toHomeomorph.apply_symm_apply (rep y))
  refine ⟨oldInclusion sq, ret, ?_, ?_⟩
  · have e : ret.comp (oldInclusion sq) = ContinuousMap.id X := by
      ext x; apply hr.injective; exact (eq _).trans (paths_left sq x 1)
    rw [e]
  · refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact { toContinuousMap := shellPaths sq
            map_zero_left := fun y => Subtype.ext (starts sq y.val)
            map_one_left := fun y => Subtype.ext (eq y).symm }

lemma oldEquiv_toFun (hr : IsEmbedding r) : (oldEquiv sq hr).toFun = oldInclusion sq := by rfl

end AlgebraicTopology.DiskAttachment

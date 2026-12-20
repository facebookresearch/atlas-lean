/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Binary dihedral actions on the quaternionic three-sphere

Left quaternion multiplication gives a concrete universal spherical cover for every dicyclic
group of order `4 * m`, with `m > 0`. Keeping track of the chosen lift matters here: the endpoint
labels are noncommutative, and changing the mark conjugates them.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Proposition 1.40, p. 72, and the family on p. 75.
-/

public noncomputable section

open Quaternion Metric Function Set Topology
open scoped Real unitInterval

namespace BinaryDihedral

-- The unit sphere, with its usual quaternion multiplication and subspace topology.
abbrev Sphere := sphere (0 : ℍ[ℝ]) 1

variable (m : ℕ) [NeZero m]

private def root (i : ZMod (2 * m)) : ℂ := ZMod.stdAddChar i
private lemma norm_root (i : ZMod (2 * m)) : ‖root m i‖ = 1 := Circle.norm_coe _
private lemma root_zero : root m 0 = 1 := AddChar.map_zero_eq_one _
private lemma root_add (i j : ZMod (2 * m)) : root m (i + j) = root m i * root m j :=
  AddChar.map_add_eq_mul ..
private lemma root_neg (i : ZMod (2 * m)) : root m (-i) = star (root m i) := by
  change (ZMod.toCircle (-i) : ℂ) = _
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]; rfl
private lemma root_half : root m m = -1 := by
  change (ZMod.toCircle (m : ZMod (2 * m)) : ℂ) = _
  rw [ZMod.toCircle_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (2 * Real.pi * Complex.I * m / (2 * m) : ℂ) = Real.pi * Complex.I by
    field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast NeZero.ne m]]
  exact Complex.exp_pi_mul_I

private def unitOf (q : ℍ[ℝ]) (h : Quaternion.normSq q = 1) : Sphere :=
  ⟨q, mem_sphere_zero_iff_norm.mpr (by
    have r := Quaternion.normSq_eq_norm_mul_self q
    nlinarith [norm_nonneg q])⟩
private def rot (i : ZMod (2 * m)) : Sphere := unitOf (root m i : ℍ[ℝ]) (by
  have h := Complex.normSq_eq_norm_sq (root m i)
  rw [norm_root] at h
  simpa [Quaternion.normSq_def', Complex.normSq_apply, sq] using h)
private def flip : Sphere := unitOf ⟨0, 0, 1, 0⟩ (by norm_num [Quaternion.normSq_def'])
private lemma rot_zero : rot m 0 = 1 := by
  apply Subtype.ext; change (root m 0 : ℍ[ℝ]) = 1; rw [root_zero, Quaternion.coeComplex_one]
private lemma rot_add (i j : ZMod (2 * m)) : rot m (i + j) = rot m i * rot m j := by
  apply Subtype.ext; change (root m (i + j) : ℍ[ℝ]) = _
  rw [root_add]; exact Quaternion.coeComplex_mul ..
private lemma flip_sq : flip * flip = rot m m := by
  apply Subtype.ext
  change (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = (root m m : ℍ[ℝ])
  rw [root_half]; ext <;> norm_num
private lemma rot_flip (i : ZMod (2 * m)) : rot m i * flip = flip * rot m (-i) := by
  apply Subtype.ext
  change (root m i : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (root m (-i) : ℍ[ℝ])
  rw [root_neg]; ext <;> simp

/-- **The binary dihedral representation by unit quaternions.** For $m>0$, let
$\zeta=e^{\pi i/m}$ in the complex subplane of the quaternions. The standard elements
$a^i$ and $xa^i$ of the dicyclic group of order $4m$ act by left multiplication by
$\zeta^i$ and $j\zeta^i$, respectively. This is a homomorphism into the unit three-sphere.
For $m=1$ the domain is cyclic of order four; $m=2$ gives the ordinary quaternion group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, p. 75 (binary dihedral generators and relations). -/
def representation : QuaternionGroup m →* Sphere where
  toFun g := match g with
    | .a i => rot m i
    | .xa i => flip * rot m i
  map_one' := rot_zero m
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j
    · exact rot_add ..
    · change flip * rot m (j - i) = rot m i * (flip * rot m j)
      rw [sub_eq_neg_add, rot_add, ← mul_assoc (rot m i) flip, rot_flip, mul_assoc]
    · change flip * rot m (i + j) = flip * rot m i * rot m j
      rw [rot_add, mul_assoc]
    · change rot m (m + j - i) = (flip * rot m i) * (flip * rot m j)
      rw [sub_eq_add_neg, rot_add, rot_add]
      calc
        rot m m * rot m j * rot m (-i) = (flip * flip) * rot m (-i + j) := by
          rw [← flip_sq, add_comm (-i), rot_add, mul_assoc]
        _ = _ := by
          rw [rot_add, mul_assoc flip (rot m i), ← mul_assoc (rot m i) flip, rot_flip]
          simp only [mul_assoc]

private lemma rot_inj : Injective (rot m) := by
  intro i j h; apply ZMod.injective_stdAddChar
  apply Complex.ext
  · exact congrArg (fun q : Sphere ↦ q.val.re) h
  · exact congrArg (fun q : Sphere ↦ q.val.imI) h
private lemma rot_ne_flip (i j : ZMod (2 * m)) : rot m i ≠ flip * rot m j := by
  intro h
  have e := congrArg (fun x : Sphere ↦ (x.val.re, x.val.imI)) h
  change ((root m i).re, (root m i).im) =
    (((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (root m j : ℍ[ℝ])).re,
      ((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (root m j : ℍ[ℝ])).imI) at e
  have hzero : (root m i).re = 0 ∧ (root m i).im = 0 := by simpa using e
  have z : root m i = 0 := Complex.ext hzero.1 hzero.2
  simpa [z] using norm_root m i

/-- **Faithfulness of the binary dihedral sphere action.** For $m>0$ the two quaternionic
families $\zeta^i$ and $j\zeta^i$, with $i$ modulo $2m$, give $4m$ distinct unit
quaternions. In particular no nonidentity group element fixes any unit quaternion under
left multiplication.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, p. 75. -/
theorem representation_injective : Injective (representation m) := by
  rintro (i | i) (j | j) h
  · exact congrArg QuaternionGroup.a (rot_inj m h)
  · exact False.elim (rot_ne_flip m i j h)
  · exact False.elim (rot_ne_flip m j i h.symm)
  · exact congrArg QuaternionGroup.xa (rot_inj m (mul_left_cancel h))

-- Coordinate formulas on both normal forms of the abstract group.
theorem representation_a (i : ZMod (2 * m)) :
    ((representation m (.a i) : Sphere) : ℍ[ℝ]) = (ZMod.stdAddChar i : ℂ) := by rfl

theorem representation_xa (i : ZMod (2 * m)) :
    ((representation m (.xa i) : Sphere) : ℍ[ℝ]) =
      (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (ZMod.stdAddChar i : ℂ) := by rfl

-- The specified left action, kept local as an instance.
@[implicit_reducible] def action : MulAction (QuaternionGroup m) Sphere :=
  MulAction.compHom _ (representation m)
attribute [local instance] action

private instance instContinuousBinaryAction : ContinuousConstSMul (QuaternionGroup m) Sphere :=
  ⟨fun _ ↦ continuous_const.mul continuous_id⟩
private instance instCancelBinaryAction : IsCancelSMul (QuaternionGroup m) Sphere where
  right_cancel' _ _ _ h := representation_injective m (mul_right_cancel h)
private instance simply : SimplyConnectedSpace Sphere :=
  simplyConnectedSpace_sphere_of_three_le_finrank (by rw [Quaternion.finrank_eq_four]; decide)

/-- **The quaternionic binary dihedral space form.** For $m>0$, take the quotient of the
unit sphere in the real quaternions by left multiplication by the $4m$ quaternions of
the binary dihedral group. The quotient has the orbit topology, not a group quotient
structure on the three-sphere.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 1.40, p. 72, and §1.3, p. 75. -/
abbrev Space := MulAction.orbitRel.Quotient (QuaternionGroup m) Sphere

-- Projection to the left orbit of a unit quaternion.
@[expose] def project : Sphere → Space m := Quotient.mk _
private theorem qc : IsQuotientCoveringMap (project m) (QuaternionGroup m) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem project_eq_iff (u v : Sphere) : project m u = project m v ↔
    ∃ g, representation m g * v = u := (qc m).apply_eq_iff_mem_orbit

/-- **The spherical cover of a binary dihedral space form.** For every positive integer
$m$, projection of the unit quaternion sphere onto its binary dihedral orbit space is
a covering map with simply connected total space. Each fiber has precisely $4m$ points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 1.40, p. 72, and the free quaternion action on p. 75. -/
theorem spherical_cover : SimplyConnectedSpace Sphere ∧ IsCoveringMap (project m) ∧
    ∀ x : Space m, Nat.card ((project m) ⁻¹' {x}) = 4 * m := by
  refine ⟨simply, (qc m).isCoveringMap, fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (qc m).surjective x
  rw [Nat.card_congr ((qc m).fiberEquivGroup ⟨v, rfl⟩), Nat.card_eq_fintype_card,
    QuaternionGroup.card]

/-- **Fundamental group of the binary dihedral space form.** Fix a lift $v$ of the
basepoint to the unit quaternion sphere. For $m>0$ the fundamental group of its binary
dihedral quotient is isomorphic to the dicyclic group of order $4m$. With multiplication
in the fundamental group given by categorical composition, a loop lifting from $v$ to
$gv$ corresponds to $g^{-1}$, not $g$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 1.40(c), p. 72, applied to the group on p. 75. The
inverse in the label accounts for the composition convention used here. -/
def label {x : Space m} (v : (project m) ⁻¹' {x}) :
    FundamentalGroup (Space m) x ≃* QuaternionGroup m :=
  ((qc m).fundamentalGroupEquiv v).trans (MulEquiv.inv' _).symm

/-- **Endpoint test for binary dihedral loop labels.** In the quaternionic cover marked
at $v$, let a loop lift from $v$ to $w$. Its label equals $g^{-1}$ if and only if
$w=\rho(g)v$, where $\rho(g)$ is the representing unit quaternion acting on the left.
This distinguishes the order of multiplication even when the acting group is nonabelian.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 1.40(c), pp. 72–74, applied to the action on p. 75;
the inverse label uses categorical composition of loops. -/
theorem label_eq_iff {x : Space m} (v : (project m) ⁻¹' {x}) (γ : Path x x)
    (L : C(I, Sphere)) (hL : project m ∘ L = γ) (h0 : L 0 = v.val) (g : QuaternionGroup m) :
    label m v (.fromPath (.mk γ)) = g⁻¹ ↔ L 1 = representation m g * v.val := by
  have h := (qc m).unop_fundamentalGroupToMulOpposite_smul (e := v) (γ := .fromPath (.mk γ))
  rw [(qc m).isCoveringMap.monodromy_eq_apply_one hL h0] at h
  change representation m _ * v.val = L 1 at h
  change ((qc m).fundamentalGroupToMulOpposite v (.fromPath (.mk γ))).unop⁻¹ = g⁻¹ ↔ _
  rw [inv_inj, ← h, mul_right_cancel_iff, (representation_injective m).eq_iff]

/-- **Changing the mark conjugates the binary dihedral label.** If the starting lift
is changed from $v$ to $hv$ over the same point of the binary dihedral quotient of the
quaternion sphere, the label of the same loop changes from $g$ to $hgh^{-1}$.

Source: Derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 1.40, p. 72, and the quaternion action on p. 75. -/
theorem label_change_mark {x : Space m} (v w : (project m) ⁻¹' {x}) (h : QuaternionGroup m)
    (hw : w.val = representation m h * v.val) (γ : FundamentalGroup (Space m) x) :
    label m w γ = h * label m v γ * h⁻¹ := by
  have eq : w = (qc m).toPermFiber x h v := Subtype.ext hw
  rw [eq]; change ((qc m).fundamentalGroupToMulOpposite _ γ).unop⁻¹ = _
  rw [(qc m).fundamentalGroupToMulOpposite_toPermFiber]
  change (h * _ * h⁻¹)⁻¹ =
    h * ((qc m).fundamentalGroupToMulOpposite v γ).unop⁻¹ * h⁻¹
  simp [mul_assoc]

/-- **The rotation subgroup of the binary dihedral group.** Inside the dicyclic group
of order $4m$ with $m>0$, this is the cyclic subgroup consisting of the elements $a^i$.
In the spherical representation these are the $2m$ complex roots of unity in the
quaternionic three-sphere.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, p. 75. The cyclic-subgroup definition also makes sense
at $m=0$, which is not one of the finite groups under discussion. -/
def rotations (m : ℕ) : Subgroup (QuaternionGroup m) := Subgroup.zpowers (.a 1)

omit [NeZero m] in
private lemma a_one_zpow (k : ℤ) : (QuaternionGroup.a 1 : QuaternionGroup m) ^ k = .a k := by
  cases k with
  | ofNat k =>
    change (QuaternionGroup.a 1 : QuaternionGroup m) ^ (k : ℤ) = .a ((k : ℤ) : ZMod (2 * m))
    rw [zpow_natCast, Int.cast_natCast, QuaternionGroup.a_one_pow]
  | negSucc k =>
    rw [zpow_negSucc, QuaternionGroup.a_one_pow]; apply inv_eq_of_mul_eq_one_right
    rw [QuaternionGroup.a_mul_a, Int.cast_negSucc, Nat.cast_add, Nat.cast_one, add_neg_cancel,
      QuaternionGroup.a_zero]

omit [NeZero m] in
theorem mem_rotations_iff (g : QuaternionGroup m) :
    g ∈ rotations m ↔ ∃ i, g = QuaternionGroup.a i := by
  change g ∈ Subgroup.zpowers (.a 1) ↔ _
  rw [Subgroup.mem_zpowers_iff]; constructor
  · rintro ⟨k, rfl⟩; exact ⟨_, a_one_zpow m k⟩
  · rintro ⟨i, rfl⟩; obtain ⟨k, hk⟩ := ZMod.intCast_surjective i
    exact ⟨k, (a_one_zpow m k).trans (congrArg QuaternionGroup.a hk)⟩

/-- **The rotation intermediate space of a binary dihedral quotient.** For $m>0$,
identify unit quaternions under the rotations $v\mapsto\zeta^i v$, with
$\zeta=e^{\pi i/m}$ and $i$ taken modulo $2m$. This orbit space with its quotient
topology lies between the three-sphere and its full binary dihedral quotient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 24, p. 81: this is the orbit space $X/H$ there, with
$X$ the unit sphere and $H$ the cyclic subgroup of index two on p. 75. -/
abbrev RotationSpace := MulAction.orbitRel.Quotient (rotations m) Sphere

@[expose] def projectRotation : Sphere → RotationSpace m := Quotient.mk _
private instance instContinuousRotationAction : ContinuousConstSMul (rotations m) Sphere :=
  ⟨fun g ↦ (continuous_const (y := representation m g.val)).mul continuous_id⟩
private instance instCancelRotationAction : IsCancelSMul (rotations m) Sphere where
  right_cancel' _ _ _ h := Subtype.ext (representation_injective m (mul_right_cancel h))
private theorem rcov : IsQuotientCoveringMap (projectRotation m) (rotations m) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

private lemma rotation_eq_iff (u v : Sphere) : projectRotation m u = projectRotation m v ↔
    ∃ i : ZMod (2 * m), rot m i * v = u := by
  rw [(rcov m).apply_eq_iff_mem_orbit]; constructor
  · rintro ⟨g, h⟩
    obtain ⟨i, hi⟩ := (mem_rotations_iff m g.val).mp g.property
    change representation m g.val * v = u at h
    rw [hi] at h; exact ⟨i, h⟩
  · rintro ⟨i, hi⟩; exact ⟨⟨.a i, (mem_rotations_iff m _).mpr ⟨i, rfl⟩⟩, hi⟩

/-- **The rotation quotient maps to the binary dihedral quotient.** Forgetting whether
two unit quaternions differ by a rotation or by a quaternion in the other coset defines
a continuous map from the cyclic orbit space to the full orbit space. Its composite
with the rotation projection is the original spherical projection.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 24, p. 81: this is the map $X/H\to X/G$ there, with
$X$ the unit sphere, $G$ the binary dihedral group and $H$ its cyclic subgroup of index two
on p. 75. -/
def compare : C(RotationSpace m, Space m) where
  toFun := Quotient.lift (project m) (fun _ _ ⟨g, h⟩ ↦ (project_eq_iff m _ _).mpr ⟨g.val, h⟩)
  continuous_toFun := continuous_quot_lift _ (qc m).continuous

@[simp] theorem compare_projectRotation (v : Sphere) :
    compare m (projectRotation m v) = project m v := by rfl

private lemma other_distinct (v : Sphere) : projectRotation m v ≠ projectRotation m (flip * v) := by
  intro h
  obtain ⟨i, hi⟩ := (rotation_eq_iff m _ _).mp h.symm
  have e : rot m i = flip := mul_right_cancel hi
  exact rot_ne_flip m i 0 (by rw [rot_zero, mul_one]; exact e)

private lemma two_fiber (v : Sphere) : (compare m) ⁻¹' {project m v} =
    {projectRotation m v, projectRotation m (flip * v)} := by
  ext y; obtain ⟨u, rfl⟩ := (rcov m).surjective y
  change project m u = project m v ↔ _
  rw [project_eq_iff, mem_insert_iff, mem_singleton_iff]; constructor
  · rintro ⟨(i | i), rfl⟩
    · exact Or.inl ((rotation_eq_iff m _ _).mpr ⟨i, rfl⟩)
    · right; apply (rotation_eq_iff m _ _).mpr; refine ⟨-i, ?_⟩
      change rot m (-i) * (flip * v) = flip * rot m i * v
      rw [← mul_assoc, rot_flip, neg_neg]
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := (rotation_eq_iff m _ _).mp h; exact ⟨.a i, hi⟩
    · obtain ⟨i, hi⟩ := (rotation_eq_iff m _ _).mp h
      exact ⟨.xa (-i), by change flip * rot m (-i) * v = u; rw [← rot_flip, mul_assoc, hi]⟩

/-- **The intermediate rotation quotient is a double cover.** For $m>0$, the map from
the cyclic rotation quotient of the unit quaternion sphere to the full binary dihedral
quotient is a covering with exactly two points in each fiber.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 24 and its part (c), p. 81, applied to the index-two
cyclic subgroup on p. 75. -/
theorem rotation_double_cover : IsCoveringMap (compare m) ∧
    ∀ x : Space m, Nat.card ((compare m) ⁻¹' {x}) = 2 := by
  constructor
  · apply isLocalHomeomorph_iff_isCoveringMap.mp
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    have h := IsLocalHomeomorphOn.of_comp_right (f := projectRotation m) (g := compare m)
      (s := univ) (qc m).isLocalHomeomorph.isLocalHomeomorphOn
      (rcov m).isLocalHomeomorph.isLocalHomeomorphOn
    simpa only [image_univ, (rcov m).surjective.range_eq] using h
  · intro x; obtain ⟨v, rfl⟩ := (qc m).surjective x
    change ((compare m) ⁻¹' {project m v}).ncard = 2
    exact ncard_eq_two.mpr ⟨_, _, other_distinct m v, two_fiber m v⟩

/-- **The two sheets over a binary dihedral orbit.** For $m>0$, the fiber over the orbit of a
unit quaternion $v$ in the intermediate double cover consists of the two distinct rotation
orbits of $v$ and $jv$.

Source: Derived from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.40, p. 72, and the index-two subgroup on p. 75. -/
theorem rotation_fiber (v : Sphere) :
    (compare m) ⁻¹' {project m v} =
      {projectRotation m v, projectRotation m (representation m (.xa 0) * v)} ∧
    projectRotation m v ≠ projectRotation m (representation m (.xa 0) * v) := by
  have h : representation m (.xa 0) = flip := by
    change flip * rot m 0 = flip; rw [rot_zero, mul_one]
  rw [h]; exact ⟨two_fiber m v, other_distinct m v⟩

/-- **Loops that close in the intermediate double cover.** Lift a loop in a binary
dihedral space form to a path of unit quaternions starting at the marked $v$. Its
projection to the rotation quotient is closed if and only if the loop's binary dihedral
label is a rotation $a^i$. The other coset changes sheets; element order alone does not
distinguish the sheets for every $m$.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 1.40, p. 72, and the two cosets on p. 75. -/
theorem rotation_closes_iff {x : Space m} (v : (project m) ⁻¹' {x}) (γ : Path x x)
    (L : C(I, Sphere)) (hL : project m ∘ L = γ) (h0 : L 0 = v.val) :
    projectRotation m (L 1) = projectRotation m (L 0) ↔
      label m v (.fromPath (.mk γ)) ∈ rotations m := by
  rw [h0, rotation_eq_iff]; constructor
  · rintro ⟨i, hi⟩
    have hz := (label_eq_iff m v γ L hL h0 (.a i)).mpr hi.symm
    rw [hz]; apply (rotations m).inv_mem; exact (mem_rotations_iff m _).mpr ⟨i, rfl⟩
  · intro h
    obtain ⟨i, hi⟩ := (mem_rotations_iff m _).mp ((rotations m).inv_mem h)
    have hz : label m v (.fromPath (.mk γ)) = (.a i : QuaternionGroup m)⁻¹ := by
      simpa only [inv_inv] using congrArg Inv.inv hi
    exact ⟨i, ((label_eq_iff m v γ L hL h0 (.a i)).mp hz).symm⟩

/-- **The rotation subgroup is the image on fundamental groups.** At the rotation
orbit of a unit quaternion $v$, the map from the intermediate double cover to the
binary dihedral space form induces a map on fundamental groups whose image consists
exactly of the classes labeled by the cyclic subgroup $\langle a\rangle$ of order $2m$.
The full fundamental group is marked using the same spherical lift $v$.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Proposition 1.39, p. 71, Proposition 1.40, p. 72, and the group on p. 75. -/
theorem mem_compare_range_iff (v : Sphere) (g : FundamentalGroup (Space m) (project m v)) :
    g ∈ (FundamentalGroup.mapOfEq (compare m) (compare_projectRotation m v)).range ↔
      label m ⟨v, rfl⟩ g ∈ rotations m := by
  let e : compare m ⁻¹' {project m v} := ⟨projectRotation m v, compare_projectRotation m v⟩
  have h := (rotation_double_cover m).1.mem_range_mapOfEq_iff_monodromy_eq e g
  refine h.trans ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  have eq : g = .fromPath (.mk γ) := congrArg FundamentalGroup.fromPath hγ.symm
  subst g
  let p := (qc m).isCoveringMap
  let L := p.liftPath γ v γ.source
  have hL : project m ∘ L = γ := p.liftPath_lifts ..
  have h0 : L 0 = v := p.liftPath_zero ..
  let D := (⟨projectRotation m, (rcov m).continuous⟩ : C(Sphere, RotationSpace m)).comp L
  have hD : compare m ∘ D = γ := hL
  have d0 : D 0 = e.val := congrArg (projectRotation m) h0
  rw [Subtype.ext_iff, (rotation_double_cover m).1.monodromy_eq_apply_one hD d0]
  change projectRotation m (L 1) = projectRotation m v ↔ _
  simpa only [h0] using rotation_closes_iff m ⟨v, rfl⟩ γ L hL h0

private def deckHom : QuaternionGroup m →* deck (project m) where
  toFun g := ⟨Homeomorph.mulLeft (representation m g), funext fun _ ↦ (qc m).map_smul g⟩
  map_one' := Subtype.ext (Homeomorph.ext (fun v ↦ by change representation m 1 * v = v; simp))
  map_mul' g h := Subtype.ext (Homeomorph.ext (fun v ↦ by
    change representation m (g * h) * v = representation m g * (representation m h * v)
    rw [map_mul, mul_assoc]))

/-- **Deck transformations of the quaternionic space form.** For $m>0$ the entire
deck group of the spherical projection to the binary dihedral orbit space is the
dicyclic group of order $4m$. A group element $g$ corresponds to left multiplication
by its representing quaternion $\rho(g)$; there are no other deck transformations.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 1.40(b), p. 72, applied to the family on p. 75. -/
def deckEquiv : QuaternionGroup m ≃* deck (project m) := MulEquiv.ofBijective (deckHom m) (by
  constructor
  · intro g h eq; apply representation_injective m
    have e := congrArg (fun d : deck (project m) ↦ d • (1 : Sphere)) eq
    change representation m g * 1 = representation m h * 1 at e; simpa using e
  · intro d
    obtain ⟨g, hg⟩ := (project_eq_iff m _ _).mp (deck.proj_smul d (1 : Sphere))
    exact ⟨g, (qc m).isCoveringMap.deck_eq_of_smul_eq (e := (1 : Sphere)) hg⟩)

theorem deckEquiv_smul (g : QuaternionGroup m) (v : Sphere) :
    deckEquiv m g • v = representation m g * v := by rfl

theorem projectRotation_eq_iff (u v : Sphere) : projectRotation m u = projectRotation m v ↔
    ∃ i, representation m (.a i) * v = u := rotation_eq_iff m u v

end BinaryDihedral

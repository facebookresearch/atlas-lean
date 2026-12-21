/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.SphereSimplyConnected
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Analysis.Quaternion
public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Tactic

/-! # The quaternion action on the cubical three-sphere -/
public noncomputable section
open Function Set Topology QuaternionGroup
namespace QuaternionScrew
local notation "G" => QuaternionGroup 2

/-- Real 4-tuples, read as the coordinates of a real quaternion: real part first, then the
$i$, $j$ and $k$ parts. -/
abbrev Vec :=
  Fin 4 → ℝ

/-- The closed interval $[-1,1]$, one side of the centered cube. -/
abbrev Side :=
  Set.Icc (-1 : ℝ) 1

/-- The centered cube $[-1,1]^3$, as triples of points of `Side`. -/
abbrev Cube :=
  Fin 3 → Side

/-- The unit sphere in the real quaternions. -/
abbrev S3 :=
  Metric.sphere (0 : Quaternion ℝ) 1

/-- The elements of the quaternion group of order eight acting by $1$, $i$, $j$ and $k$, one for
each coordinate direction. -/
def axis : Fin 4 → G :=
  ![1, a 1, xa 0, xa 3]

/-- The central element of the quaternion group of order eight, acting by $-1$. -/
def central : G :=
  a 2

-- Encode the eight signed coordinate directions. The two quaternion normal forms are
-- i^n and j*i^n; in particular j*i is minus k.
private def dimSign : G → Fin 4 × Bool
  | a n => ![(0, false), (1, false), (0, true), (1, true)] n
  | xa n => ![(2, false), (3, true), (2, true), (3, false)] n

private lemma axis_slot : ∀ i : Fin 4, dimSign (axis i) = (i, false) := by decide

private lemma opp_slot :
    ∀ d : G, dimSign (central * d) = ((dimSign d).1, !(dimSign d).2) := by decide

private lemma all_dir :
    ∀ d : G,
      d = if (dimSign d).2 then central * axis (dimSign d).1 else axis (dimSign d).1 :=
  by decide

private lemma comm_z : ∀ g : G, central * g = g * central := by decide

private lemma center_pow : ∀ g : G, g ≠ 1 → g = central ∨ g * g = central := by decide

private def read (v : Vec) (d : G) : ℝ :=
  if (dimSign d).2 then -v (dimSign d).1 else v (dimSign d).1

private lemma read_axis (v : Vec) (i : Fin 4) : read v (axis i) = v i := by
  simp [read, axis_slot]

private lemma neg_read (v : Vec) (d : G) : read v (central * d) = -read v d := by
  rw [read, opp_slot]; unfold read; cases (dimSign d).2 <;> simp

private def perm (g : G) (v : Vec) : Vec := fun i ↦ read v (g⁻¹ * axis i)

private lemma read_perm (g : G) (v : Vec) (d : G) :
    read (perm g v) d = read v (g⁻¹ * d) := by
  have e := all_dir d; cases h : (dimSign d).2
  · rw [h] at e; change (if (dimSign d).2 then _ else _) = _; rw [h]
    simp only [Bool.false_eq_true, ite_false] at e ⊢
    exact congrArg (fun c ↦ read v (g⁻¹ * c)) e.symm
  · rw [h] at e; simp only [ite_true] at e
    calc
      read (perm g v) d = -read v (g⁻¹ * axis (dimSign d).1) := by
        unfold read; rw [h]
        rfl
      _ = read v (g⁻¹ * d) := by
        conv_rhs => rw [e, ← mul_assoc, ← comm_z g⁻¹, mul_assoc, neg_read]

private lemma readC (d : G) : Continuous (read · d) := by
  unfold read; split_ifs
  · exact (continuous_apply _).neg
  · exact continuous_apply _

/-- The boundary of the four-dimensional cube $[-1,1]^4$: every coordinate has absolute value at
most $1$, and some coordinate has absolute value exactly $1$. -/
abbrev Skin :=
  { v : Vec // (∀ i, |v i| ≤ 1) ∧ ∃ i, |v i| = 1 }

private lemma skin_norm (v : Skin) : ‖v.val‖ = 1 := by
  apply le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr v.property.1)
  obtain ⟨i, eq⟩ := v.property.2; exact eq.ge.trans (norm_le_pi_norm v.val i)

private lemma of_norm {v : Vec} (hv : ‖v‖ = 1) : (∀ i, |v i| ≤ 1) ∧ ∃ i, |v i| = 1 := by
  have h : ∀ i, |v i| ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mp hv.le
  refine ⟨h, ?_⟩; by_contra! e
  have n : ‖v‖ < 1 :=
    (pi_norm_lt_iff (by norm_num)).mpr (fun i ↦ lt_of_le_of_ne (h i) (e i))
  linarith

private lemma read_bound (v : Skin) (d : G) : |read v.val d| ≤ 1 := by
  unfold read
  split_ifs <;> simpa using v.property.1 _

private lemma peak (v : Skin) : ∃ d, read v.val d = 1 := by
  obtain ⟨i, h⟩ := v.property.2
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with e | e
  · exact ⟨axis i, (read_axis ..).trans e⟩
  · exact ⟨central * axis i, by rw [neg_read, read_axis, e, neg_neg]⟩

/-- The action of an element of the quaternion group of order eight on `Skin`, by the signed
permutation of coordinates that corresponds to left multiplication by its unit quaternion. -/
def move (g : G) (v : Skin) : Skin := by
  refine ⟨perm g v.val, fun i ↦ read_bound v _, ?_⟩; obtain ⟨d, h⟩ := peak v
  have eq := read_perm g v.val (g * d); rw [inv_mul_cancel_left, h] at eq
  refine ⟨(dimSign (g * d)).1, ?_⟩; have he := congrArg abs eq; unfold read at he
  split_ifs at he <;> simpa only [abs_neg, abs_one] using he

instance skinAction : MulAction G Skin where
  smul := move
  one_smul
    v := by
    apply Subtype.ext; funext i; change read v.val (1⁻¹ * axis i) = _
    rw [inv_one, one_mul, read_axis]
  mul_smul g h
    v := by
    apply Subtype.ext; funext i
    change read v.val ((g * h)⁻¹ * axis i) = read (perm h v.val) (g⁻¹ * axis i)
    rw [read_perm, mul_inv_rev, mul_assoc]

private lemma read_move (g : G) (v : Skin) (d : G) : read (g • v).val d = read v.val (g⁻¹ * d) :=
  read_perm ..

instance skinCont : ContinuousConstSMul G Skin where
  continuous_const_smul
    g := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    exact (readC _).comp continuous_subtype_val

private lemma free {g : G} (v : Skin) (eq : g • v = v) : g = 1 := by
  by_contra ng
  have f : central • v = v := by
    rcases center_pow g ng with e | e
    · exact e ▸ eq
    · rw [← e, mul_smul, eq, eq]
  obtain ⟨d, h⟩ := peak v; have z := read_move central v d
  rw [f, show central⁻¹ = central by decide, neg_read, h] at z; norm_num at z

instance skinFree : IsCancelSMul G Skin :=
  ⟨fun g h v eq ↦ by
    have hg := free v (g := h⁻¹ * g) (by rw [mul_smul, eq, inv_smul_smul])
    exact (inv_mul_eq_one.mp hg).symm⟩

private def bound (v : Cube) : Vec :=
  Fin.cons 1 (fun i ↦ (v i).val)

/-- The cube as the face of `Skin` on which the real coordinate is $1$: $(x,y,z)$ goes to
$(1,x,y,z)$. -/
def chamber (v : Cube) : Skin :=
  ⟨bound v, by
    constructor
    · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact (by norm_num : |(1 : ℝ)| ≤ 1)
      · exact abs_le.mpr (v j).property
    · exact ⟨0, by change |(1 : ℝ)| = 1; norm_num⟩⟩

lemma chamber_at (v : Cube) :
    (chamber v).val 0 = 1 ∧ ∀ i : Fin 3, (chamber v).val i.succ = (v i).val :=
  ⟨rfl, fun _ ↦ rfl⟩

lemma chamberC : Continuous chamber := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact continuous_const
  · exact continuous_subtype_val.comp (continuous_apply j)

lemma chamber_inj : Injective chamber := by
  intro u v e; funext i; apply Subtype.ext
  exact congrArg (fun w : Skin ↦ w.val i.succ) e

private def tail (v : Skin) : Cube := fun i ↦ ⟨v.val i.succ, abs_le.mp (v.property.1 _)⟩

private lemma chamber_tail (v : Skin) (h : v.val 0 = 1) : chamber (tail v) = v := by
  apply Subtype.ext; funext i; exact Fin.cases h.symm (fun _ ↦ rfl) i

private lemma into_chamber (v : Skin) : ∃ g : G, ∃ u : Cube, g • v = chamber u := by
  obtain ⟨d, eq⟩ := peak v; refine ⟨d⁻¹, tail (d⁻¹ • v), (chamber_tail _ ?_).symm⟩
  change read v.val (d⁻¹⁻¹ * axis 0) = 1
  rw [inv_inv, show axis 0 = 1 by decide, mul_one]; exact eq

private def E : Quaternion ℝ ≃L[ℝ] Vec :=
  (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).toContinuousLinearEquiv

private lemma tuple (q : Quaternion ℝ) : E q = ![q.re, q.imI, q.imJ, q.imK] := rfl

private def quat (v : Vec) : Quaternion ℝ :=
  E.symm v

private lemma packed (v : Vec) : quat v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

private lemma not_zero {V : Type*} [SeminormedAddCommGroup V] {x : V} (h : ‖x‖ = 1) :
    x ≠ 0 := by rintro rfl; rw [norm_zero] at h; norm_num at h

private lemma qpos (v : Skin) : 0 < ‖quat v.val‖ :=
  norm_pos_iff.mpr
    (fun e ↦ not_zero (skin_norm v) (E.symm.injective (e.trans E.symm.map_zero.symm)))

private lemma vpos (q : S3) : 0 < ‖E q.val‖ := by
  apply norm_pos_iff.mpr; intro e
  apply not_zero (show ‖q.val‖ = 1 by simp)
  exact E.injective (e.trans E.map_zero.symm)

/-- Radial projection of a point of `Skin`, read as a quaternion, onto the unit sphere. -/
def radial (v : Skin) : S3 :=
  ⟨‖quat v.val‖⁻¹ • quat v.val, by
    change dist _ 0 = 1
    rw [dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (qpos v).ne']⟩

private def cubical (q : S3) : Skin :=
  ⟨‖E q.val‖⁻¹ • E q.val,
    of_norm
      (by
        rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (vpos q).ne'])⟩

/-- Radial normalization $v\mapsto v/\lVert v\rVert$ as a homeomorphism from `Skin` onto `S3`. -/
def radialHomeo : Skin ≃ₜ S3 where
  toFun := radial
  invFun := cubical
  left_inv
    v := by
    apply Subtype.ext; change ‖E (_ • quat v.val)‖⁻¹ • E (_ • quat v.val) = _
    rw [map_smul, show E (quat v.val) = v.val from E.apply_symm_apply _,
      norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), skin_norm, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (qpos v).ne', one_smul]
  right_inv
    q := by
    apply Subtype.ext
    change ‖E.symm (_ • E q.val)‖⁻¹ • E.symm (_ • E q.val) = _
    rw [map_smul, E.symm_apply_apply,
      norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      show ‖q.val‖ = 1 by simp, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ (vpos q).ne', one_smul]
  continuous_toFun := by
    have c : Continuous (fun v : Skin ↦ quat v.val) :=
      E.symm.continuous.comp continuous_subtype_val
    exact ((c.norm.inv₀ (fun v ↦ (qpos v).ne')).smul c).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun q : S3 ↦ E q.val) :=
      E.continuous.comp continuous_subtype_val
    exact ((c.norm.inv₀ (fun q ↦ (vpos q).ne')).smul c).subtype_mk _

/-- The unit quaternion by which an element of the quaternion group of order eight acts. -/
def unitQ : G → Quaternion ℝ
  | a n => ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩] n
  | xa n => ![⟨0, 0, 1, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩] n

-- This finite table identifies the signed coordinate permutation with left quaternion
-- multiplication, including the signs of the three quarter turns.
private lemma mult_table (g : G) (v : Vec) : quat (perm g v) = unitQ g * quat v := by
  cases g with
  | a i =>
    fin_cases i
    · change (⟨v 0, v 1, v 2, v 3⟩ : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ * ⟨v 0, v 1, v 2, v 3⟩
      ext <;> simp
    · change
        (⟨-v 1, v 0, -v 3, v 2⟩ : Quaternion ℝ) = ⟨0, 1, 0, 0⟩ * ⟨v 0, v 1, v 2, v 3⟩
      ext <;> simp
    · change
        (⟨-v 0, -v 1, -v 2, -v 3⟩ : Quaternion ℝ) = ⟨-1, 0, 0, 0⟩ * ⟨v 0, v 1, v 2, v 3⟩
      ext <;> simp
    · change
        (⟨v 1, -v 0, v 3, -v 2⟩ : Quaternion ℝ) = ⟨0, -1, 0, 0⟩ * ⟨v 0, v 1, v 2, v 3⟩
      ext <;> simp
  | xa i =>
    fin_cases i
    · change
        (⟨-v 2, v 3, v 0, -v 1⟩ : Quaternion ℝ) = ⟨0, 0, 1, 0⟩ * ⟨v 0, v 1, v 2, v 3⟩
      ext <;> simp
    · change
        (⟨v 3, v 2, -v 1, -v 0⟩ : Quaternion ℝ) = ⟨0, 0, 0, -1⟩ * ⟨v 0, v 1, v 2, v 3⟩
      ext <;> simp
    · change
        (⟨v 2, -v 3, -v 0, v 1⟩ : Quaternion ℝ) = ⟨0, 0, -1, 0⟩ * ⟨v 0, v 1, v 2, v 3⟩
      ext <;> simp
    · change
        (⟨-v 3, -v 2, v 1, v 0⟩ : Quaternion ℝ) = ⟨0, 0, 0, 1⟩ * ⟨v 0, v 1, v 2, v 3⟩
      ext <;> simp

private lemma normQ (g : G) : ‖unitQ g‖ = 1 := by
  have eq : Quaternion.normSq (unitQ g) = 1 := by
    cases g with
    | a i =>
      fin_cases i
      · change Quaternion.normSq (⟨1, 0, 0, 0⟩ : Quaternion ℝ) = 1
        norm_num [Quaternion.normSq_def']
      · change Quaternion.normSq (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = 1
        norm_num [Quaternion.normSq_def']
      · change Quaternion.normSq (⟨-1, 0, 0, 0⟩ : Quaternion ℝ) = 1
        norm_num [Quaternion.normSq_def']
      · change Quaternion.normSq (⟨0, -1, 0, 0⟩ : Quaternion ℝ) = 1
        norm_num [Quaternion.normSq_def']
    | xa i =>
      fin_cases i
      · change Quaternion.normSq (⟨0, 0, 1, 0⟩ : Quaternion ℝ) = 1
        norm_num [Quaternion.normSq_def']
      · change Quaternion.normSq (⟨0, 0, 0, -1⟩ : Quaternion ℝ) = 1
        norm_num [Quaternion.normSq_def']
      · change Quaternion.normSq (⟨0, 0, -1, 0⟩ : Quaternion ℝ) = 1
        norm_num [Quaternion.normSq_def']
      · change Quaternion.normSq (⟨0, 0, 0, 1⟩ : Quaternion ℝ) = 1
        norm_num [Quaternion.normSq_def']
  rw [Quaternion.normSq_eq_norm_mul_self] at eq; nlinarith [norm_nonneg (unitQ g)]

private lemma action_radial (g : G) (v : Skin) :
    (radial (g • v)).val = unitQ g * (radial v).val := by
  change _ • quat (perm g v) = unitQ g * (_ • quat v.val); rw [mult_table]
  change ‖quat (perm g v.val)‖⁻¹ • _ = _
  rw [mult_table, norm_mul, normQ, one_mul, mul_smul_comm]

scoped instance sphereAction : MulAction G S3 where
  smul g v := radialHomeo (g • radialHomeo.symm v)
  one_smul
    v := by
    change radialHomeo ((1 : G) • radialHomeo.symm v) = v
    rw [one_smul, radialHomeo.apply_symm_apply]
  mul_smul g h
    v := by
    change
      radialHomeo ((g * h) • radialHomeo.symm v) =
        radialHomeo (g • radialHomeo.symm (radialHomeo (h • radialHomeo.symm v)))
    rw [mul_smul, radialHomeo.symm_apply_apply]

lemma sphere_action (g : G) (v : S3) : (g • v).val = unitQ g * v.val := by
  have h := action_radial g (radialHomeo.symm v)
  change _ = unitQ g * (radialHomeo (radialHomeo.symm v)).val at h
  rw [radialHomeo.apply_symm_apply] at h; exact h

lemma radial_smul (g : G) (v : Skin) : radialHomeo (g • v) = g • radialHomeo v := by
  change _ = radialHomeo (g • radialHomeo.symm (radialHomeo v))
  rw [radialHomeo.symm_apply_apply]

scoped instance sphereContinuous : ContinuousConstSMul G S3 where
  continuous_const_smul
    g :=
    radialHomeo.continuous.comp
      ((continuous_const_smul g).comp radialHomeo.symm.continuous)

scoped instance sphereFree : IsCancelSMul G S3 :=
  ⟨fun g h v eq ↦ by
    apply IsCancelSMul.right_cancel g h (radialHomeo.symm v)
    exact radialHomeo.injective eq⟩

/-- The orbit space of `S3` under left multiplication by the quaternion group of order eight,
that is, $S^3/Q_8$. -/
abbrev Spherical :=
  MulAction.orbitRel.Quotient G S3

/-- The orbit map from `S3` onto `Spherical`. -/
def sphereProjection : S3 → Spherical :=
  Quotient.mk _

lemma spherical_cover : IsQuotientCoveringMap sphereProjection G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

scoped instance sphereSC : SimplyConnectedSpace S3 :=
  simplyConnectedSpace_sphere_of_three_le_finrank
    (by rw [Quaternion.finrank_eq_four]; decide)

private def entry (u : Cube) :=
  radialHomeo (chamber u)

private def out (u : Cube) :=
  sphereProjection (entry u)

private lemma out_surj : Surjective out := by
  intro y
  obtain ⟨w, rfl⟩ := Quotient.exists_rep y
  obtain ⟨g, u, e⟩ := into_chamber (radialHomeo.symm w); refine ⟨u, ?_⟩
  change sphereProjection (radialHomeo (chamber u)) = _
  rw [← e, radial_smul, radialHomeo.apply_symm_apply, spherical_cover.map_smul]; rfl

private lemma out_eq (u v : Cube) : out u = out v ↔ ∃ g : G, g • chamber u = chamber v := by
  change sphereProjection (entry u) = sphereProjection (entry v) ↔ _
  rw [eq_comm, spherical_cover.apply_eq_iff_mem_orbit]; apply exists_congr; intro g
  change g • radialHomeo (chamber u) = radialHomeo (chamber v) ↔ _
  rw [← radial_smul, radialHomeo.injective.eq_iff]

-- The positive directions i,j,k in cyclic coordinate order.
/-- The elements acting by $i$, $j$ and $k$, for `i = 0, 1, 2`. -/
def generator (i : Fin 3) : G :=
  axis i.succ

private def rev (s : Side) : Side :=
  ⟨-s.val, by constructor <;> linarith [s.property.1, s.property.2]⟩

/-- The quarter-turn face map in coordinate direction `j`. It sends $(x,y,z)$ to $(-x,-z,y)$
for `j = 0`, to $(z,-y,-x)$ for `j = 1` and to $(-y,x,-z)$ for `j = 2`. A point on the lower
face $p_j=-1$ goes to the point it is glued to on the upper face. -/
def turn (j : Fin 3) (p : Cube) : Cube :=
  ![![rev (p 0), rev (p 2), p 1], ![p 2, rev (p 1), rev (p 0)],
      ![rev (p 1), p 0, rev (p 2)]]
    j

lemma face_formulas (p : Cube) :
    (turn 0 p 1).val = -(p 2).val ∧
      (turn 0 p 2).val = (p 1).val ∧
        (turn 1 p 2).val = -(p 0).val ∧
          (turn 1 p 0).val = (p 2).val ∧
            (turn 2 p 0).val = -(p 1).val ∧ (turn 2 p 1).val = (p 0).val :=
  by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One screw move: `p` lies on the lower face in some coordinate `i`, and `q` is its image
under `turn i`. -/
@[expose]
def Screw (p q : Cube) : Prop :=
  ∃ i : Fin 3, (p i).val = -1 ∧ q = turn i p

/-- The quarter-turn screw cube: the quotient of `Cube` by the relation generated by `Screw`,
with the quotient topology. -/
abbrev Space :=
  Quot Screw

/-- The point of `Space` represented by a point of the cube. -/
def point (p : Cube) : Space :=
  Quot.mk Screw p

lemma pointQ : IsQuotientMap point :=
  isQuotientMap_quot_mk

private lemma core_read (i : Fin 3) (p : Cube) :
    ((generator i) • chamber p).val 0 = -(p i).val := by fin_cases i <;> rfl

private lemma turn_at (i : Fin 3) (p : Cube) (h : (p i).val = -1) :
    generator i • chamber p = chamber (turn i p) := by
  have neg : ∀ r : ℝ, r = -1 → -r = 1 := by intro r eq; rw [eq, neg_neg]
  apply Subtype.ext; funext j
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact neg _ h
    | exact (neg _ h).symm

lemma screw_eq (i : Fin 3) (p q : Cube) :
    generator i • chamber p = chamber q ↔ (p i).val = -1 ∧ q = turn i p := by
  constructor
  · intro e; have h := congrArg (fun s : Skin ↦ s.val 0) e
    rw [core_read, (chamber_at q).1] at h; have w : (p i).val = -1 := by linarith
    exact ⟨w, chamber_inj (e.symm.trans (turn_at i p w))⟩
  · rintro ⟨h, rfl⟩; exact turn_at i p h

private lemma casesG :
    ∀ g : G, g = 1 ∨ g = central ∨ ∃ i : Fin 3, g = generator i ∨ g = (generator i)⁻¹ :=
  by decide

private lemma center_chamber (p q : Cube) : central • chamber p ≠ chamber q := by
  intro eq; have h := congrArg (fun s : Skin ↦ s.val 0) eq; change (-1 : ℝ) = 1 at h
  norm_num at h

lemma same (p q : Cube) : point p = point q ↔ ∃ g : G, g • chamber p = chamber q := by
  constructor
  · intro h; apply (out_eq ..).mp
    let f :=
      Quot.lift (r := Screw) out
        (by
          rintro u v ⟨i, lo, rfl⟩
          exact (out_eq ..).mpr ⟨generator i, turn_at i u lo⟩)
    exact congrArg f h
  · rintro ⟨g, e⟩; rcases casesG g with rfl | rfl | ⟨i, rfl | rfl⟩
    · rw [one_smul] at e; exact congrArg point (chamber_inj e)
    · exact (center_chamber p q e).elim
    · exact Quot.sound ⟨i, (screw_eq ..).mp e⟩
    · have h : generator i • chamber q = chamber p := by rw [← e, smul_inv_smul]
      exact (Quot.sound (r := Screw) ⟨i, (screw_eq ..).mp h⟩).symm

/-- **The quarter-turn screw cube is homeomorphic to the quaternionic space form.**

Identify each pair of opposite cube faces by a right-handed quarter turn and translation to
the opposite face. This topological quotient is homeomorphic to the orbit space of the unit
quaternion three-sphere under left multiplication by $Q_8=\{\pm1,\pm i,\pm j,\pm k\}$.

Source: Derived here for the screw cube posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
def chamberHomeo : Space ≃ₜ Spherical := by
  let f :=
    Quot.lift (r := Screw) out
      (by rintro u v ⟨i, lo, rfl⟩; exact (out_eq ..).mpr ⟨generator i, turn_at i u lo⟩)
  have c : Continuous f :=
    pointQ.continuous_iff.mpr
      (spherical_cover.continuous.comp (radialHomeo.continuous.comp chamberC))
  have sur : Surjective f := fun z ↦ by obtain ⟨p, h⟩ := out_surj z; exact ⟨point p, h⟩
  have inj : Injective f := by rintro ⟨u⟩ ⟨v⟩ e; exact (same u v).mpr ((out_eq u v).mp e)
  let _ : CompactSpace Space := Quot.compactSpace
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj, sur⟩) c

lemma chamber_mk (p : Cube) :
    chamberHomeo (point p) = sphereProjection (radialHomeo (chamber p)) := by rfl

instance Hausdorff : T2Space Space :=
  chamberHomeo.isEmbedding.t2Space

/-- The covering map from `S3` to `Space`: the orbit map to `Spherical` followed by the inverse
of `chamberHomeo`. -/
def projection :=
  chamberHomeo.symm ∘ sphereProjection

/-- **The unit quaternion sphere is a universal cover of the quarter-turn screw cube.**

The projection from the three-sphere of unit real quaternions to the cube with right-handed
quarter-turn face identifications is a quotient covering for the action of the quaternion
group of order eight, and its total space is simply connected.

Source: Derived here for the screw cube posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
lemma universal : IsQuotientCoveringMap projection G ∧ SimplyConnectedSpace S3 :=
  ⟨spherical_cover.homeomorph_comp _, sphereSC⟩

lemma at_cube (v : Cube) : projection (radialHomeo (chamber v)) = point v :=
  chamberHomeo.symm_apply_eq.mpr (chamber_mk _).symm

lemma sheets (v : Space) : Nat.card (projection ⁻¹' { v }) = 8 := by
  obtain ⟨p, h⟩ := universal.1.surjective v
  exact
    (Nat.card_congr (universal.1.fiberEquivGroup ⟨p, h⟩)).trans
      (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])

/-- **The fundamental group of the quarter-turn screw cube is the quaternion group.**

At every point of the quotient of the cube by the three right-handed quarter-turn
identifications of opposite faces, the fundamental group is isomorphic to the quaternion group
$Q_8$ of order eight.

Source: This computation is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
def fundamental (v : Space) : FundamentalGroup Space v ≃* G :=
  (universal.1.fundamentalGroupEquiv
        (⟨(universal.1.surjective v).choose, (universal.1.surjective v).choose_spec⟩ :
          projection ⁻¹' { v })).trans
    (MulEquiv.inv' G).symm

/-- **Equality in the screw cube is equality or one face identification in either direction.**

Two representatives in the closed cube have the same image in the quarter-turn quotient if and
only if they are equal, one is the specified positive screw image of the other on its lower
face, or the same holds with the representatives exchanged.

Source: Derived here for the screw cube posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
lemma point_rel (u v : Cube) : point u = point v ↔ u = v ∨ Screw u v ∨ Screw v u := by
  rw [same]; constructor
  · rintro ⟨g, eq⟩; rcases casesG g with rfl | rfl | ⟨i, rfl | rfl⟩
    · rw [one_smul] at eq; exact .inl (chamber_inj eq)
    · exact (center_chamber u v eq).elim
    · exact .inr (.inl ⟨i, (screw_eq i u v).mp eq⟩)
    · exact .inr (.inr ⟨i, (screw_eq i v u).mp (by rw [← eq, smul_inv_smul])⟩)
  · rintro (rfl | ⟨i, e, rfl⟩ | ⟨i, e, rfl⟩)
    · exact ⟨1, one_smul ..⟩
    · exact ⟨generator i, turn_at i _ e⟩
    · exact ⟨(generator i)⁻¹, by rw [← turn_at i _ e, inv_smul_smul]⟩

lemma turn_four (i : Fin 3) (u : Cube) : turn i (turn i (turn i (turn i u))) = u := by
  funext j; apply Subtype.ext
  fin_cases i <;> fin_cases j <;>
    simp [turn, rev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

lemma turn_normal (i : Fin 3) (p : Cube) : (turn i p i).val = -(p i).val := by
  fin_cases i <;> rfl

lemma turn_coordinates (i j : Fin 3) (p : Cube) :
    (turn i p j).val =
      ![![-(p 0).val, -(p 2).val, (p 1).val], ![(p 2).val, -(p 1).val, -(p 0).val],
          ![-(p 1).val, (p 0).val, -(p 2).val]]
        i j :=
  by fin_cases i <;> fin_cases j <;> rfl

private def minus : Side :=
  ⟨-1, by norm_num, by norm_num⟩

private def plus : Side :=
  ⟨1, by norm_num, by norm_num⟩

def corner : Cube := fun _ ↦ minus

def tip (i : Fin 3) : Cube := fun j ↦ if j = i then plus else minus

private def slide (t : unitInterval) : Side :=
  ⟨2 * t.val - 1, by linarith [t.2.1], by linarith [t.2.2]⟩

def axisPath (i : Fin 3) : Path corner (tip i) where
  toFun t j := if j = i then slide t else minus
  continuous_toFun := by
    apply continuous_pi; intro j; by_cases h : j = i
    · simp only [ite_eq_left h]
      exact
        ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _
    · simp [h, continuous_const]
  source' := by
    funext j
    split_ifs <;>
      first
      | rfl
      | apply Subtype.ext; change 2 * (0 : ℝ) - 1 = -1; ring
  target' := by
    funext j; unfold tip
    split_ifs <;>
      first
      | rfl
      | apply Subtype.ext; change 2 * (1 : ℝ) - 1 = 1; ring

lemma axis_fixed (i j : Fin 3) (t : unitInterval) (h : j ≠ i) :
    (axisPath i t j).val = -1 := by
  change (if j = i then slide t else minus).val = _
  rw [ite_eq_right h]; rfl

private def shifts : Fin 3 → G :=
  ![1, xa 0, a 3]

private lemma tip_move (i : Fin 3) : shifts i • chamber (tip 0) = chamber (tip i) := by
  apply Subtype.ext; funext j
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | change - -(1 : ℝ) = 1; norm_num

private def liftPoint (u : Cube) : S3 :=
  radialHomeo (chamber u)

private def liftPath (i : Fin 3) : Path (liftPoint corner) (liftPoint (tip i)) :=
  (axisPath i).map (radialHomeo.continuous.comp chamberC)

-- To lift the return x-edge, translate its reverse until it begins at the end
-- of the chosen outgoing edge. Both returns project to the very same edge downstairs.
private def back (i : Fin 3) : Path (liftPoint (tip i)) (shifts i • liftPoint corner) :=
  (((liftPath 0).symm).map (continuous_const_smul (shifts i))).cast
    ((congrArg radialHomeo (tip_move i)).symm.trans (radial_smul ..)) rfl

private def roundTrip (i : Fin 3) :
    Path (liftPoint corner) (shifts i • liftPoint corner) :=
  (liftPath i).trans (back i)

def edgeLoop (i : Fin 3) : Path (point corner) (point corner) :=
  ((roundTrip i).map universal.1.continuous).cast (at_cube corner).symm
    ((at_cube corner).symm.trans (universal.1.map_smul (shifts i)).symm)

def markGroup : FundamentalGroup Space (point corner) ≃* G :=
  (universal.1.fundamentalGroupEquiv
        (⟨liftPoint corner, at_cube corner⟩ : projection ⁻¹' {point corner})).trans
    (MulEquiv.inv' G).symm

private lemma label (i : Fin 3) :
    markGroup (FundamentalGroup.fromPath (.mk (edgeLoop i))) = (shifts i)⁻¹ := by
  let e : projection ⁻¹' {point corner} := ⟨liftPoint corner, at_cube corner⟩
  have ht : roundTrip i 1 = shifts i • e.val := (roundTrip i).target
  have hs : roundTrip i 0 = e.val := (roundTrip i).source
  have hp : projection ∘ (roundTrip i).toContinuousMap = edgeLoop i := rfl
  have eq :=
    universal.1.fundamentalGroupToMulOpposite_apply_mk_eq (e := e) (g := shifts i) (γ :=
      edgeLoop i) (Γ := (roundTrip i).toContinuousMap) hp hs ht
  exact congrArg (fun z : Gᵐᵒᵖ ↦ z.unop⁻¹) eq

/-- **Two corner edge loops of the screw cube have quaternion labels −j and i.**

Base the screw cube at its all-negative corner. Follow the positive $y$-edge or the positive
$z$-edge, then return along the reverse of the positive $x$-edge in the quotient. Under the
fundamental-group identification marked by the radial lift of the starting corner, these loops
have labels $-j$ and $i$, respectively.

Source: Derived here for the screw cube posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
lemma edge_labels :
    markGroup (FundamentalGroup.fromPath (.mk (edgeLoop 1))) = xa 2 ∧
      markGroup (FundamentalGroup.fromPath (.mk (edgeLoop 2))) = a 1 :=
  by rw [label, label]; decide

lemma edge_loop_path (i : Fin 3) (t : unitInterval) :
    edgeLoop i t =
      if h : t.val ≤ 1 / 2 then
        point (axisPath i ⟨2 * t.val, by linarith [t.2.1], by linarith⟩)
      else
        point
          (axisPath 0
            (unitInterval.symm ⟨2 * t.val - 1, by linarith, by linarith [t.2.2]⟩)) := by
  change projection (((liftPath i).trans (back i)) t) = _; rw [Path.trans_apply]
  split_ifs with h
  · exact at_cube _
  · exact (universal.1.map_smul (shifts i)).trans (at_cube _)

lemma edge_generators :
    Subgroup.closure
        ({FundamentalGroup.fromPath (.mk (edgeLoop 1)),
            FundamentalGroup.fromPath (.mk (edgeLoop 2))} :
          Set (FundamentalGroup Space (point corner))) =
      ⊤ := by
  let l := FundamentalGroup.fromPath (.mk (edgeLoop 1))
  let r := FundamentalGroup.fromPath (.mk (edgeLoop 2))
  let H := Subgroup.closure ({ l, r } : Set (FundamentalGroup Space (point corner)))
  have hl : l ∈ H := Subgroup.subset_closure (Set.mem_insert ..)
  have hr : r ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply top_unique; intro x _
  obtain ⟨n, h | h⟩ :=
    (by decide : ∀ g : G, ∃ n : Fin 4, g = (a 1) ^ n.val ∨ g = xa 2 * (a 1) ^ n.val)
      (markGroup x)
  · have eq : x = r ^ n.val :=
      markGroup.injective
        (by rw [map_pow, show markGroup r = a 1 from edge_labels.2]; exact h)
    exact eq ▸ H.pow_mem hr n.val
  · have eq : x = l * r ^ n.val :=
      markGroup.injective
        (by
          rw [map_mul, map_pow, show markGroup r = a 1 from edge_labels.2,
            show markGroup l = xa 2 from edge_labels.1]
          exact h)
    exact eq ▸ H.mul_mem hl (H.pow_mem hr n.val)

lemma chamber_quaternion (p : Cube) :
    (radialHomeo (chamber p)).val =
      let q : Quaternion ℝ := ⟨1, (p 0).val, (p 1).val, (p 2).val⟩
      ‖q‖⁻¹ • q :=
  by rfl

lemma right_screw (i : Fin 3) (p : Cube) (h : (p i).val = -1) :
    point (turn i p) = point p ∧ (turn i p i).val = 1 :=
  ⟨(Quot.sound (r := Screw) ⟨i, h, rfl⟩).symm, by rw [turn_normal, h, neg_neg]⟩


-- Recenter the standard unit cube without changing the handedness of the three screws.
private def recenter : unitInterval ≃ₜ Side where
  toFun := slide
  invFun s := ⟨(s.val + 1) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩
  left_inv t := Subtype.ext (by change (2 * t.val - 1 + 1) / 2 = t.val; ring)
  right_inv s := Subtype.ext (by change 2 * ((s.val + 1) / 2) - 1 = s.val; ring)
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk _

def centered : (Fin 3 → unitInterval) ≃ₜ Cube := Homeomorph.piCongrRight (fun _ ↦ recenter)

def unitTurn (j : Fin 3) (p : Fin 3 → unitInterval) : Fin 3 → unitInterval :=
  ![![unitInterval.symm (p 0), unitInterval.symm (p 2), p 1],
    ![p 2, unitInterval.symm (p 1), unitInterval.symm (p 0)],
    ![unitInterval.symm (p 1), p 0, unitInterval.symm (p 2)]] j

private lemma center_turn (i : Fin 3) (p : Fin 3 → unitInterval) :
    centered (unitTurn i p) = turn i (centered p) := by
  have h (t : unitInterval) : recenter (unitInterval.symm t) = rev (recenter t) := by
    apply Subtype.ext; change 2 * (1 - t.val) - 1 = -(2 * t.val - 1); ring
  funext j; fin_cases i <;> fin_cases j <;> first | rfl | exact h _

def UnitScrew (p q : Fin 3 → unitInterval) : Prop :=
  ∃ i : Fin 3, p i = 0 ∧ q = unitTurn i p

def unitCubeQuotient : Quot UnitScrew ≃ₜ Space := by
  apply Homeomorph.Quot.congr centered
  intro p q
  have h (i : Fin 3) : (centered p i).val = -1 ↔ p i = 0 := by
    change 2 * (p i).val - 1 = -1 ↔ _; constructor
    · intro eq; apply Subtype.ext; change (p i).val = 0; linarith
    · intro eq; rw [eq]; norm_num
  change (∃ i, p i = 0 ∧ q = unitTurn i p) ↔ _
  unfold Screw; apply exists_congr; intro i; rw [h, ← center_turn, centered.injective.eq_iff]

end QuaternionScrew

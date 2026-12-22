/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sphere.DiskBoundaryQuotient
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Folding a sphere onto a disk and collapsing its rim

Orthogonal projection to the equatorial disk identifies reflected pairs. Collapsing the
rim gives a surjective nullhomotopic sphere self-map; the equator is precisely the fiber
of the specified target pole.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  p. 8 (disk quotient), §2.2, p. 134 and Exercise 4, p. 155. Page numbers refer to that edition.
-/

public noncomputable section

open Metric Module Submodule Set
open scoped RealInnerProductSpace

namespace AlgebraicTopology.SphereFold

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "S" => sphere (0 : V) 1
local notation "P" p => (ℝ ∙ (p : V))ᗮ
local notation "D" p => closedBall (0 : P p) 1

/-- **Orthogonal projection from a sphere to its equatorial disk.** For a unit vector $p$,
project each unit vector orthogonally into the closed unit ball of $p^\perp$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Exercise 4, p. 155, poses the degree-zero surjection problem.
The projection used here is part of the construction. -/
def projection (p : S) : C(S, D p) where
  toFun x := ⟨(P p).orthogonalProjectionOnto x.val, mem_closedBall_zero_iff.mpr
    (((P p).norm_orthogonalProjectionOnto_apply_le x.val).trans_eq (norm_eq_of_mem_sphere x))⟩
  continuous_toFun :=
    ((P p).orthogonalProjectionOnto.continuous.comp continuous_subtype_val).subtype_mk _

private lemma decomposition (p x : S) :
    ((projection p x).val : V) + ⟪(p : V), (x : V)⟫ • (p : V) = (x : V) := by
  rw [add_comm, ← starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere p)]
  exact (ℝ ∙ (p : V)).starProjection_add_starProjection_orthogonal _

private lemma height_sq (p x : S) :
    ⟪(p : V), (x : V)⟫ ^ 2 + ‖(projection p x).val‖ ^ 2 = 1 := by
  have h := norm_sq_eq_add_norm_sq_starProjection (x : V) (ℝ ∙ (p : V))
  rw [norm_eq_of_mem_sphere x, one_pow, starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere p),
    norm_smul, norm_eq_of_mem_sphere p, mul_one, Real.norm_eq_abs, sq_abs] at h
  exact h.symm

private lemma lift_norm (p : S) (y : D p) :
    ‖((y.val : P p) : V) + Real.sqrt (1 - ‖y.val‖ ^ 2) • (p : V)‖ = 1 := by
  have hy := mem_closedBall_zero_iff.mp y.property
  have h0 : 0 ≤ 1 - ‖y.val‖ ^ 2 := by nlinarith [norm_nonneg y.val]
  have h := norm_add_sq_real ((y.val : P p) : V) (Real.sqrt (1 - ‖y.val‖ ^ 2) • (p : V))
  rw [real_inner_smul_right, mem_orthogonal_singleton_iff_inner_left.mp y.val.property,
    norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere p, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_one, Real.sq_sqrt h0] at h
  change _ = ‖y.val‖ ^ 2 + _ + _ at h
  nlinarith [norm_nonneg (((y.val : P p) : V) + Real.sqrt (1 - ‖y.val‖ ^ 2) • (p : V))]

-- The positive hemisphere section, also defined at the rim.
private def upper (p : S) : C(D p, S) where
  toFun y := ⟨y.val.val + Real.sqrt (1 - ‖y.val‖ ^ 2) • p.val,
    mem_sphere_zero_iff_norm.mpr (lift_norm p y)⟩
  continuous_toFun := by fun_prop

private lemma projection_upper (p : S) (y : D p) : projection p (upper p y) = y := by
  apply Subtype.ext
  change (P p).orthogonalProjectionOnto (y.val.val + _ • (p : V)) = y.val
  rw [map_add, map_smul, orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    smul_zero, add_zero, orthogonalProjectionOnto_mem_subspace_eq_self]

private lemma height_upper (p : S) (y : D p) :
    ⟪(p : V), (upper p y : V)⟫ = Real.sqrt (1 - ‖y.val‖ ^ 2) := by
  change ⟪(p : V), y.val.val + _ • (p : V)⟫ = _
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p,
    mem_orthogonal_singleton_iff_inner_right.mp y.val.property]; ring

private lemma upper_of_nonneg (p x : S) (hx : 0 ≤ ⟪(p : V), (x : V)⟫) :
    upper p (projection p x) = x := by
  have hr : 1 - ‖(projection p x).val‖ ^ 2 = ⟪(p : V), (x : V)⟫ ^ 2 := by
    linarith [height_sq p x]
  apply Subtype.ext
  change ((projection p x).val : V) + Real.sqrt _ • (p : V) = (x : V)
  rw [hr, Real.sqrt_sq hx]; exact decomposition p x

private lemma upper_nonneg (p : S) (y : D p) : 0 ≤ ⟪(p : V), (upper p y : V)⟫ := by
  rw [height_upper]; exact Real.sqrt_nonneg _

private def upperSide (p : S) : C(D p, {x : S // 0 ≤ ⟪(p : V), (x : V)⟫}) where
  toFun y := ⟨upper p y, upper_nonneg p y⟩
  continuous_toFun := (upper p).continuous.subtype_mk (upper_nonneg p)

/-- **The closed hemisphere is the equatorial disk.** In a real inner product space, for
any unit normal $p$, orthogonal projection identifies the closed hemisphere of points with
nonnegative $p$-coordinate homeomorphically with the closed unit ball of $p^\perp$.
Its inverse sends $y$ to $y+\sqrt{1-\|y\|^2}\,p$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Exercise 4, p. 155, poses the sphere surjection problem, not this
coordinate homeomorphism. The hemisphere formula in arbitrary dimension is derived here. -/
def hemisphereDisk (p : S) : {x : S // 0 ≤ ⟪(p : V), (x : V)⟫} ≃ₜ D p where
  toFun x := projection p x.val
  invFun := upperSide p
  left_inv x := Subtype.ext (upper_of_nonneg p x.val x.property)
  right_inv := projection_upper p
  continuous_toFun := (projection p).continuous.comp continuous_subtype_val
  continuous_invFun := (upperSide p).continuous

lemma hemisphereDisk_apply (p : S) (x : {x : S // 0 ≤ ⟪(p : V), (x : V)⟫}) :
    hemisphereDisk p x = projection p x := by unfold hemisphereDisk; rfl

lemma hemisphereDisk_symm_val (p : S) (y : D p) :
    ((hemisphereDisk p).symm y).val.val = y.val.val + Real.sqrt (1 - ‖y.val‖ ^ 2) • p.val := by
  rfl

-- Mathlib's reflection in the chosen hyperplane, restricted to the unit sphere.
abbrev mirror (p x : S) : S := ⟨(P p).reflection x.val,
  mem_sphere_zero_iff_norm.mpr (((P p).reflection.norm_map _).trans
    (norm_eq_of_mem_sphere x))⟩

private lemma mirror_val (p x : S) : (mirror p x : V) =
    ((projection p x).val : V) - ⟪(p : V), (x : V)⟫ • (p : V) := by
  change (P p).reflection x.val = _
  rw [reflection_apply]
  change 2 • ((projection p x).val : V) - x.val = _
  calc
    _ = 2 • ((projection p x).val : V) -
        (((projection p x).val : V) + ⟪(p : V), (x : V)⟫ • (p : V)) :=
      congrArg (fun v => 2 • ((projection p x).val : V) - v) (decomposition p x).symm
    _ = _ := by rw [two_smul]; abel

@[simp] lemma projection_mirror (p x : S) : projection p (mirror p x) = projection p x := by
  apply Subtype.ext
  change (P p).orthogonalProjectionOnto (mirror p x : V) = (projection p x).val
  rw [mirror_val, map_sub, map_smul,
    orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero, sub_zero,
    orthogonalProjectionOnto_mem_subspace_eq_self]

/-- **Fibers of the orthogonal sphere projection.** Two unit vectors project to the same
point of the equatorial disk precisely when they coincide or one is the reflection of the
other in the equator's hyperplane.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Exercise 4, p. 155, for the problem. The fiber description is derived here. -/
theorem projection_eq_iff (p x y : S) : projection p y = projection p x ↔
    y = x ∨ y = mirror p x := by
  refine ⟨fun h => ?_, fun h => h.elim (fun e => e ▸ rfl) (fun e => e ▸ projection_mirror _ _)⟩
  have hx := height_sq p x
  have hy := height_sq p y
  rw [h] at hy
  have hs : ⟪(p : V), (y : V)⟫ ^ 2 = ⟪(p : V), (x : V)⟫ ^ 2 := by linarith
  have hd := (decomposition p y).symm
  rw [h] at hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e | e
  · exact Or.inl (Subtype.ext (hd.trans (e ▸ decomposition p x)))
  · right; apply Subtype.ext
    rw [hd, e, neg_smul, ← sub_eq_add_neg, ← mirror_val]

variable [FiniteDimensional ℝ V]

private lemma dim (p : S) : finrank ℝ V = finrank ℝ (P p) + 1 := by
  have hp : p.val ≠ 0 := fun h => by simpa [h] using norm_eq_of_mem_sphere p
  rw [← (ℝ ∙ (p : V)).finrank_add_finrank_orthogonal, finrank_span_singleton hp, add_comm]

private lemma nontrivialPlane (p : S) (hd : 1 < finrank ℝ V) : Nontrivial (P p) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by have := dim p; omega)

private def collapse (p q : S) (hd : 1 < finrank ℝ V) : C(D p, S) := by
  letI := nontrivialPlane p hd
  exact ⟨fun y => diskBoundaryQuotientSphere (P p) (dim p) q (Quotient.mk _ y),
    (diskBoundaryQuotientSphere (P p) (dim p) q).continuous.comp continuous_quotient_mk'⟩

/-- **A sphere fold with a prescribed exceptional value.** In a finite-dimensional real
inner product space of dimension at least two, project the unit sphere onto its equatorial
disk perpendicular to a unit vector $p$ and collapse the disk boundary. Use a chosen
continuous linear equivalence from $p^\perp$ to $q^\perp$ in identifying the quotient
with the sphere, sending the collapsed class to the chosen unit vector $q$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8, for the disk quotient. The construction for the problem
posed in §2.2, Exercise 4, p. 155, is derived here. -/
def fold (p q : S) (hd : 1 < finrank ℝ V) : C(S, S) := (collapse p q hd).comp (projection p)

private lemma collapse_isQuotientMap (p q : S) (hd : 1 < finrank ℝ V) :
    Topology.IsQuotientMap (collapse p q hd) := by
  let := nontrivialPlane p hd
  exact (diskBoundaryQuotientSphere (P p) (dim p) q).isQuotientMap.comp isQuotientMap_quotient_mk'

private lemma disk_eq_of_regular (p q : S) (hd : 1 < finrank ℝ V) (x y : D p)
    (he : collapse p q hd y = collapse p q hd x) (hx : collapse p q hd x ≠ q) : y = x := by
  let := nontrivialPlane p hd
  have hq := (diskBoundaryQuotientSphere (P p) (dim p) q).injective he
  rcases Quotient.exact hq with h | h
  · exact h
  · exact (hx ((diskBoundaryQuotientSphere_eq_pole_iff (P p) (dim p) q _).mpr h.2)).elim

lemma fold_surjective (p q : S) (hd : 1 < finrank ℝ V) : Function.Surjective (fold p q hd) :=
  (collapse_isQuotientMap p q hd).surjective.comp (fun y => ⟨upper p y, projection_upper p y⟩)

lemma fold_nullhomotopic (p q : S) (hd : 1 < finrank ℝ V) : (fold p q hd).Nullhomotopic := by
  let : ContractibleSpace (D p) := Metric.contractibleSpace_closedBall zero_le_one
  exact ((id_nullhomotopic (D p)).comp_left (projection p)).comp_right (collapse p q hd)

/-- **The equatorial fold is a nullhomotopic quotient map.** For a finite-dimensional real
inner product space of dimension at least two, every choice of normal and target pole gives
a quotient map from its unit sphere onto itself that is homotopic to a constant.

Source: Posed for surjectivity and integer degree in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 4, p. 155. The quotient and nullhomotopy for prescribed poles are derived here. -/
theorem fold_quotient_nullhomotopic (p q : S) (hd : 1 < finrank ℝ V) :
    Topology.IsQuotientMap (fold p q hd) ∧ (fold p q hd).Nullhomotopic :=
  ⟨.of_surjective_continuous (fold_surjective p q hd) (fold p q hd).continuous,
    fold_nullhomotopic p q hd⟩

/-- **The exceptional fiber is exactly the equator.** The fold with normal $p$ and target
pole $q$ sends a unit vector $x$ to $q$ precisely when $x$ is perpendicular to $p$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8, for collapsing the boundary. The fiber formula for the
fold constructed for §2.2, Exercise 4, p. 155, is derived here. -/
theorem fold_eq_pole_iff (p q : S) (hd : 1 < finrank ℝ V) (x : S) :
    fold p q hd x = q ↔ ⟪(p : V), (x : V)⟫ = 0 := by
  let := nontrivialPlane p hd
  change diskBoundaryQuotientSphere (P p) (dim p) q (Quotient.mk _ (projection p x)) = q ↔ _
  rw [diskBoundaryQuotientSphere_eq_pole_iff]
  change ‖(P p).starProjection x.val‖ = 1 ↔ _
  simpa only [norm_eq_of_mem_sphere x] using
    ((mem_iff_norm_starProjection (P p) x.val).symm.trans mem_orthogonal_singleton_iff_inner_right)

/-- **Each other fiber consists of one distinct reflected pair.** Away from the exceptional
value $q$, the entire fiber through a point $x$ consists of $x$ and its reflection in
$p^\perp$, which are distinct. Thus every such fiber has exactly two elements.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Exercise 4, p. 155, for the surjection problem. The fiber calculation
for this particular solution is derived here. -/
theorem fiber_off_pole (p q : S) (hd : 1 < finrank ℝ V) (x : S) (hx : fold p q hd x ≠ q) :
    mirror p x ≠ x ∧ (fold p q hd) ⁻¹' {fold p q hd x} = {x, mirror p x} := by
  let := nontrivialPlane p hd
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    have he := ((P p).reflection_eq_self_iff _).mp hv
    exact hx ((fold_eq_pole_iff p q hd x).mpr (mem_orthogonal_singleton_iff_inner_right.mp he))
  · ext y
    change fold p q hd y = fold p q hd x ↔ y = x ∨ y = mirror p x
    rw [← projection_eq_iff]
    exact ⟨fun h => disk_eq_of_regular p q hd _ _ h hx, congrArg (collapse p q hd)⟩

/-- **Continuous inverse branches away from the equatorial fold's exceptional value.**
For a positive-dimensional sphere fold with target pole $q$, there are two continuous
maps from the punctured target sphere back to the source. At each target point they
select distinct preimages and together exhaust its fiber. The second branch is the
reflection of the first one across the source equator.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8, for collapsing the disk boundary. The continuous branches
for this solution to §2.2, Exercise 4, p. 155, are derived here. -/
theorem inverse_branches (p q : S) (hd : 1 < finrank ℝ V) :
    ∃ a b : C(↑({q}ᶜ : Set S), S), ∀ z,
      fold p q hd (a z) = z.val ∧ fold p q hd (b z) = z.val ∧ a z ≠ b z ∧
      b z = mirror p (a z) ∧ (fold p q hd) ⁻¹' {z.val} = {a z, b z} := by
  let c := collapse p q hd
  let U : Set S := {q}ᶜ
  let c' := U.restrictPreimage c
  have hq : Topology.IsQuotientMap c := collapse_isQuotientMap p q hd
  have he : IsHomeomorph c' := isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨hq.restrictPreimage_isOpen isClosed_singleton.isOpen_compl, by
      intro x y h
      exact Subtype.ext (disk_eq_of_regular p q hd y.val x.val (congrArg Subtype.val h) y.property)⟩
  let e := IsHomeomorph.homeomorph c' he
  let a : C(U, S) := (upper p).comp ⟨fun z => (e.symm z).val,
    continuous_subtype_val.comp e.symm.continuous⟩
  let b : C(U, S) := ⟨fun z => mirror p (a z), by
    apply Continuous.subtype_mk
    exact (P p).reflection.continuous.comp (continuous_subtype_val.comp a.continuous)⟩
  refine ⟨a, b, fun z => ?_⟩
  have ha : fold p q hd (a z) = z.val := by
    change c (projection p (upper p (e.symm z).val)) = _
    rw [projection_upper]
    exact congrArg Subtype.val (e.apply_symm_apply z)
  have hb : fold p q hd (b z) = z.val := by
    change c (projection p (mirror p (a z))) = _
    rw [projection_mirror]; exact ha
  obtain ⟨hneq, hset⟩ := fiber_off_pole p q hd (a z) (ha ▸ z.property)
  exact ⟨ha, hb, hneq.symm, rfl, ha ▸ hset⟩

end AlgebraicTopology.SphereFold

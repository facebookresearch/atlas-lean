/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Field.UnitBall
import MathlibExt.Topology.FixedPoint.Brouwer

/-!
# The quaternionic Hopf bundle over the four-sphere

Use right quaternionic lines. In half-size sphere coordinates the projection sends a unit pair
`(x, y)` to `(x * star y, normSq x)`. Right multiplication preserves this point. The
fiber coordinate is recovered by the quaternionic Hermitian pairing with a chosen lift.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.2, Examples 4.44–4.46, printed pp. 377–378.
-/

public noncomputable section
open Metric Set Function Topology Quaternion
namespace QuaternionicHopf
local notation "Q" => ℍ[ℝ]
local notation "N" => Quaternion.normSq (R := ℝ)

-- The unit quaternions, with their usual group structure and topology.
abbrev Fiber := sphere (0 : Q) 1
/-- **Unit quaternion pairs in the Hopf bundle.** The total space consists of all pairs
$(x,y)$ of quaternions with $|x|^2+|y|^2=1$, with the subspace topology. This is the
seven-sphere in the eight-dimensional real inner product space $\mathbb H^2$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.46, p. 378, with $n=1$. -/
abbrev Total := {a : Q × Q // N a.1 + N a.2 = 1}
/-- **Coordinates for the base of the quaternionic Hopf bundle.** A point is a pair
$(w,t)\in\mathbb H\times\mathbb R$ with $|w|^2=t(1-t)$. The round four-sphere has
coordinates $(2w,2t-1)$; the poles are $(0,1)$ and $(0,0)$ in the first coordinates.

Source: These coordinates are derived here for the quaternionic projective line in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.46, p. 378. -/
abbrev Base := {b : Q × ℝ // N b.1 = b.2 * (1 - b.2)}

private lemma sq_norm (q : Q) : N q = ‖q‖ ^ 2 := by rw [normSq_eq_norm_mul_self, sq]
private lemma norm_one (u : Fiber) : N u.val = 1 := by
  rw [sq_norm, mem_sphere_zero_iff_norm.mp u.2]; norm_num
private def ofNormOne (q : Q) (h : N q = 1) : Fiber := ⟨q, mem_sphere_zero_iff_norm.mpr (by
  rw [sq_norm] at h; nlinarith [norm_nonneg q])⟩

/-- **The quaternionic Hopf projection.** A unit quaternion pair $(x,y)$ maps to
$(w,t)=(x\bar y,|x|^2)$, or $(2x\bar y,|x|^2-|y|^2)$ on the round sphere. The order
of multiplication is for quaternionic lines with scalars acting on the right.

Source: This polynomial form is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.46, p. 378 and the local coordinates of Example 4.44, p. 377. -/
@[expose] def projection : C(Total, Base) := ⟨fun v ↦ ⟨(v.val.1 * star v.val.2, N v.val.1), by
  change N (v.val.1 * star v.val.2) = N v.val.1 * (1 - N v.val.1)
  rw [map_mul, normSq_star]; congr 1; linarith [v.property]⟩, by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).mul
      (continuous_snd.comp continuous_subtype_val).star).prodMk
      (continuous_normSq.comp (continuous_fst.comp continuous_subtype_val))⟩

-- Right multiplication of both entries, in particular not left multiplication on the pair.
@[expose] def translate (v : Total) (u : Fiber) : Total :=
  ⟨(v.val.1 * u.val, v.val.2 * u.val), by simp [map_mul, norm_one, v.property]⟩

private lemma unit_conj (u : Fiber) : u.val * star u.val = 1 := by rw [self_mul_star, norm_one]; rfl
@[simp] theorem projection_translate (v : Total) (u : Fiber) :
    projection (translate v u) = projection v := by
  apply Subtype.ext; apply Prod.ext
  · change _ * u.val * star (_ * u.val) = _
    rw [star_mul, mul_assoc, ← mul_assoc u.val, unit_conj, one_mul]; rfl
  · change N (_ * u.val) = _; rw [map_mul, norm_one, mul_one]; rfl

private def pairing (v a : Total) : Q := star v.val.1 * a.val.1 + star v.val.2 * a.val.2
private lemma diag (v : Total) : star v.val.1 * v.val.1 + star v.val.2 * v.val.2 = 1 := by
  rw [star_mul_self, star_mul_self, ← Quaternion.coe_add, v.property]; rfl
private lemma pair_translate (v : Total) (u : Fiber) : pairing v (translate v u) = u.val := by
  change star _ * (_ * _) + star _ * (_ * _) = _
  rw [← mul_assoc, ← mul_assoc, ← add_mul, diag, one_mul]

private lemma recover (v a : Total) (h : projection v = projection a) :
    v.val.1 * pairing v a = a.val.1 ∧ v.val.2 * pairing v a = a.val.2 := by
  have hxy : v.val.1 * star v.val.2 = a.val.1 * star a.val.2 := congrArg (fun b : Base ↦ b.val.1) h
  have hx : N v.val.1 = N a.val.1 := congrArg (fun b : Base ↦ b.val.2) h
  have hy : N v.val.2 = N a.val.2 := by linarith [v.property, a.property]
  have hyx : v.val.2 * star v.val.1 = a.val.2 * star a.val.1 := by
    simpa only [star_mul, star_star] using congrArg star hxy
  constructor
  · unfold pairing
    rw [mul_add, ← mul_assoc, ← mul_assoc, self_mul_star, hx, ← self_mul_star, hxy,
      mul_assoc, mul_assoc, ← mul_add, diag, mul_one]
  · unfold pairing
    rw [mul_add, ← mul_assoc, ← mul_assoc, hyx, self_mul_star, hy, ← self_mul_star,
      mul_assoc, mul_assoc, ← mul_add, diag, mul_one]

/-- **The relative phase of two lifts in the quaternionic Hopf bundle.** If unit pairs
$v$ and $a$ have the same projection, exactly one unit quaternion carries $v$ to $a$ by
right multiplication. Its value is $\bar v_1a_1+\bar v_2a_2$, continuous in the two
lifts even when one of their coordinates vanishes.

Source: The phase formula is derived here for the fibers in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.46, p. 378. -/
def phase (v a : Total) (h : projection v = projection a) : Fiber := ofNormOne (pairing v a) (by
  obtain ⟨hx, hy⟩ := recover v a h
  have eq := a.property
  rw [← hx, ← hy, map_mul, map_mul, ← add_mul, v.property, one_mul] at eq
  exact eq)

theorem phase_val (v a : Total) (h : projection v = projection a) :
    (phase v a h).val = star v.val.1 * a.val.1 + star v.val.2 * a.val.2 := by rfl

theorem translate_phase (v a : Total) (h : projection v = projection a) :
    translate v (phase v a h) = a := Subtype.ext (Prod.ext (recover v a h).1 (recover v a h).2)

theorem phase_translate (v : Total) (u : Fiber) :
    phase v (translate v u) (projection_translate v u).symm = u := Subtype.ext (pair_translate v u)

theorem continuous_phase {X : Type*} [TopologicalSpace X] {v a : X → Total}
    (hv : Continuous v) (ha : Continuous a) (h : ∀ x, projection (v x) = projection (a x)) :
    Continuous (fun x ↦ phase (v x) (a x) (h x)) := by
  apply Continuous.subtype_mk
  have c₁ (f : X → Total) (hc : Continuous f) :=
    continuous_fst.comp (continuous_subtype_val.comp hc)
  have c₂ (f : X → Total) (hc : Continuous f) :=
    continuous_snd.comp (continuous_subtype_val.comp hc)
  exact ((c₁ v hv).star.mul (c₁ a ha)).add ((c₂ v hv).star.mul (c₂ a ha))

theorem continuous_translate : Continuous (fun a : Total × Fiber ↦ translate a.1 a.2) := by
  apply Continuous.subtype_mk
  have u := continuous_subtype_val.comp (continuous_snd (X := Total) (Y := Fiber))
  have v := continuous_subtype_val.comp (continuous_fst (X := Total) (Y := Fiber))
  exact ((continuous_fst.comp v).mul u).prodMk ((continuous_snd.comp v).mul u)

abbrev northSet : Set Base := {b | 0 < b.val.2}
abbrev southSet : Set Base := {b | b.val.2 < 1}
private def swapT : C(Total, Total) := ⟨fun v ↦ ⟨(v.val.2, v.val.1), by
  change N v.val.2 + N v.val.1 = 1; rw [add_comm, v.property]⟩,
  by apply Continuous.subtype_mk; exact continuous_swap.comp continuous_subtype_val⟩
private def swapB : C(Base, Base) := ⟨fun b ↦ ⟨(star b.val.1, 1 - b.val.2), by
  change N (star b.val.1) = (1 - b.val.2) * (1 - (1 - b.val.2))
  rw [normSq_star, b.property]; ring⟩,
  by apply Continuous.subtype_mk
     exact ((continuous_fst.comp continuous_subtype_val).star).prodMk
       (continuous_const.sub (continuous_snd.comp continuous_subtype_val))⟩
private lemma swap_proj (v : Total) : projection (swapT v) = swapB (projection v) := by
  apply Subtype.ext; apply Prod.ext
  · change v.val.2 * star v.val.1 = star (v.val.1 * star v.val.2); rw [star_mul, star_star]
  · change N v.val.2 = 1 - N v.val.1; linarith [v.property]
private lemma swap_twice (b : Base) : swapB (swapB b) = b := by
  apply Subtype.ext; apply Prod.ext
  · exact star_star _
  · change 1 - (1 - b.val.2) = _; ring

/-- **A northern lift of the quaternionic Hopf map.** In base coordinates $(w,t)$ with
$|w|^2=t(1-t)$ and $t>0$, a continuous section is given by the unit pair
$(\sqrt t,\bar w/\sqrt t)$. Its first quaternionic coordinate is positive real.

Source: This positive-coordinate formula is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Examples 4.44–4.46, pp. 377–378. -/
def north : C({b : Base // 0 < b.val.2}, Total) := ⟨fun b ↦
  ⟨((√b.val.val.2 : ℝ), (√b.val.val.2)⁻¹ • star b.val.val.1), by
    have h := Real.sq_sqrt b.property.le
    change N ((√b.val.val.2 : ℝ) : Q) + N ((√b.val.val.2)⁻¹ • star b.val.val.1) = 1
    rw [normSq_coe, normSq_smul, normSq_star, b.val.property, inv_pow, h]
    field_simp [b.property.ne']; ring⟩, by
  apply Continuous.subtype_mk
  have c := continuous_subtype_val.comp (continuous_subtype_val (p := fun b : Base ↦ 0 < b.val.2))
  have r := Real.continuous_sqrt.comp (continuous_snd.comp c)
  exact (Quaternion.continuous_coe.comp r).prodMk
    ((r.inv₀ (fun b ↦ (Real.sqrt_pos.mpr b.property).ne')).smul
    (continuous_fst.comp c).star)⟩

theorem projection_north (b : northSet) : projection (north b) = b.val := by
  apply Subtype.ext; apply Prod.ext
  · change (↑(√b.val.val.2) : Q) * star ((√b.val.val.2)⁻¹ • star b.val.val.1) = _
    rw [Quaternion.star_smul, star_star, Quaternion.coe_mul_eq_smul,
      smul_inv_smul₀ (Real.sqrt_pos.mpr b.property).ne']
  · change N ((√b.val.val.2 : ℝ) : Q) = _; rw [normSq_coe, Real.sq_sqrt b.property.le]

/-- **A southern lift of the quaternionic Hopf map.** On the open set $t<1$ of the
quaternionic base sphere $|w|^2=t(1-t)$, a continuous section is the unit pair
$(w/\sqrt{1-t},\sqrt{1-t})$. Its second quaternionic coordinate is positive real.

Source: This positive-coordinate formula is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Examples 4.44–4.46, pp. 377–378. -/
def south : C({b : Base // b.val.2 < 1}, Total) := swapT.comp (north.comp
  ⟨fun b ↦ ⟨swapB b.val, sub_pos.mpr b.property⟩,
    (swapB.continuous.comp continuous_subtype_val).subtype_mk _⟩)

theorem projection_south (b : southSet) : projection (south b) = b.val :=
  (swap_proj _).trans ((congrArg swapB (projection_north _)).trans (swap_twice b.val))

/-- **Product charts of the quaternionic Hopf bundle.** Let $s$ be a continuous lift
on a subset $U$ of the base four-sphere. Then $(b,u)\mapsto s(b)u$ is a homeomorphism
from $U\times S^3$ to the inverse image of $U$. Under this chart the projection is the first
coordinate; the second records the unique right quaternionic phase.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Examples 4.44–4.46, pp. 377–378. The chart for an arbitrary
section is derived here. -/
def chart {U : Set Base} (s : C(U, Total)) (hs : ∀ b, projection (s b) = b.val) :
    U × Fiber ≃ₜ projection ⁻¹' U where
  toFun t := ⟨translate (s t.1) t.2, by
    change projection _ ∈ U; rw [projection_translate, hs]; exact t.1.2⟩
  invFun a := (⟨projection a.val, a.property⟩, phase (s ⟨_, a.property⟩) a.val (hs _))
  left_inv := by
    rintro ⟨b, u⟩; apply Prod.ext
    · exact Subtype.ext ((projection_translate ..).trans (hs b))
    · have hb : (⟨projection (translate (s b) u), by
        rw [projection_translate, hs]; exact b.2⟩ : U) = b :=
        Subtype.ext ((projection_translate ..).trans (hs b))
      apply Subtype.ext; change pairing (s _) (translate (s b) u) = u.val
      rw [hb]; exact pair_translate ..
  right_inv a := Subtype.ext (translate_phase _ a.val (hs ⟨_, a.property⟩))
  continuous_toFun := (continuous_translate.comp
    ((s.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun a : projection ⁻¹' U ↦ (⟨projection a.val, a.property⟩ : U)) :=
      (projection.continuous.comp continuous_subtype_val).subtype_mk _
    exact c.prodMk (continuous_phase (s.continuous.comp c) continuous_subtype_val _)

@[simp] theorem chart_apply {U : Set Base} (s : C(U, Total)) (hs : ∀ b, projection (s b) = b.val)
    (b : U) (u : Fiber) : (chart s hs (b, u)).val = translate (s b) u := by rfl

theorem locally_trivial (b : Base) : ∃ U : Set Base, IsOpen U ∧ b ∈ U ∧
    ∃ f : U × Fiber ≃ₜ projection ⁻¹' U, ∀ x u, projection (f (x, u)).val = x.val := by
  have mk (U : Set Base) (hU : IsOpen U) (hb : b ∈ U) (s : C(U, Total))
      (hs : ∀ u, projection (s u) = u.val) : IsOpen U ∧ b ∈ U ∧
      ∃ f : U × Fiber ≃ₜ projection ⁻¹' U, ∀ x u, projection (f (x, u)).val = x.val :=
    And.intro hU (And.intro hb (Exists.intro (chart s hs)
      (fun (x : U) (u : Fiber) ↦ (projection_translate (s x) u).trans (hs x))))
  by_cases h : 0 < b.val.2
  · exact ⟨northSet, mk _ (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
      h north projection_north⟩
  · exact ⟨southSet, mk _ (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
      (by change b.val.2 < 1; linarith) south projection_south⟩

/-- **The unit-pair model is homeomorphic to the round seven-sphere.** The quaternionic
Hopf total space identifies by its coordinate pair with the Euclidean unit sphere of
$\mathbb H\oplus_2\mathbb H$. Its ambient real dimension is eight.

Source: The coordinate identification is given here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.46, p. 378. -/
def totalSphere : Total ≃ₜ sphere (0 : WithLp 2 (Q × Q)) 1 where
  toFun v := ⟨WithLp.toLp 2 v.val, mem_sphere_zero_iff_norm.mpr (by
    have eq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 v.val)
    change _ = ‖v.val.1‖^2 + ‖v.val.2‖^2 at eq
    rw [← sq_norm, ← sq_norm, v.property] at eq; nlinarith [norm_nonneg (WithLp.toLp 2 v.val)])⟩
  invFun v := ⟨WithLp.ofLp v.val, by
    change N v.val.fst + N v.val.snd = 1
    rw [sq_norm, sq_norm, ← WithLp.prod_norm_sq_eq_of_L2, mem_sphere_zero_iff_norm.mp v.2]
    norm_num⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk; exact (WithLp.prod_continuous_toLp ..).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk; exact (WithLp.prod_continuous_ofLp ..).comp continuous_subtype_val

/-- **Round four-sphere coordinates for the quaternionic Hopf projection.** The map
$(w,t)\mapsto(2w,2t-1)$ is a homeomorphism from $|w|^2=t(1-t)$ onto the unit sphere
of the five-dimensional real inner product space $\mathbb H\oplus_2\mathbb R$.

Source: This coordinate form of the base sphere is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.46, p. 378. -/
def baseSphere : Base ≃ₜ sphere (0 : WithLp 2 (Q × ℝ)) 1 where
  toFun b := ⟨WithLp.toLp 2 ((2 : ℝ) • b.val.1, 2 * b.val.2 - 1), mem_sphere_zero_iff_norm.mpr (by
    let z := WithLp.toLp 2 ((2 : ℝ) • b.val.1, 2 * b.val.2 - 1)
    have eq := WithLp.prod_norm_sq_eq_of_L2 z
    change ‖z‖^2 = ‖(2 : ℝ) • b.val.1‖^2 + ‖2 * b.val.2 - 1‖^2 at eq
    rw [← sq_norm, normSq_smul, b.property, Real.norm_eq_abs, sq_abs] at eq
    change ‖z‖ = 1; nlinarith [norm_nonneg z])⟩
  invFun z := ⟨((1 / 2 : ℝ) • z.val.fst, (z.val.snd + 1) / 2), by
    have eq := WithLp.prod_norm_sq_eq_of_L2 z.val
    rw [mem_sphere_zero_iff_norm.mp z.2, ← sq_norm, Real.norm_eq_abs, sq_abs] at eq
    change N ((1 / 2 : ℝ) • z.val.fst) = _; rw [normSq_smul]; dsimp; nlinarith⟩
  left_inv b := by
    apply Subtype.ext; apply Prod.ext
    · change (1 / 2 : ℝ) • ((2 : ℝ) • b.val.1) = _; rw [smul_smul]; norm_num
    · change (2 * b.val.2 - 1 + 1) / 2 = b.val.2; ring
  right_inv z := by
    apply Subtype.ext; apply (WithLp.equiv 2 (Q×ℝ)).injective; apply Prod.ext
    · change (2 : ℝ) • ((1 / 2 : ℝ) • z.val.fst) = _; rw [smul_smul]; norm_num
    · change 2 * ((z.val.snd + 1) / 2) - 1 = z.val.snd; ring
  continuous_toFun := by
    apply Continuous.subtype_mk; apply (WithLp.prod_continuous_toLp ..).comp; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

theorem ambient_dimensions : Module.finrank ℝ (WithLp 2 (Q × Q)) = 8 ∧
    Module.finrank ℝ (WithLp 2 (Q × ℝ)) = 5 := by
  constructor <;> rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod] <;>
    simp [Quaternion.finrank_eq_four]

private lemma onto : Surjective projection := by
  intro b; by_cases h : 0 < b.val.2
  · exact ⟨north ⟨b, h⟩, projection_north _⟩
  · exact ⟨south ⟨b, by linarith⟩, projection_south _⟩

theorem quotient_projection : IsQuotientMap projection := by
  have : CompactSpace Total := totalSphere.symm.compactSpace
  exact .of_surjective_continuous onto projection.continuous

/-- **Transition function of the quaternionic Hopf bundle.** On $0<t<1$, the unit
quaternion changing the northern lift to the southern lift has value $w/|w|$. Thus
changing from the southern to the northern fiber coordinate multiplies the coordinate
on the left by $w/|w|$, although the principal action itself is on the right.

Source: This overlap formula is derived here for the bundle in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Examples 4.44–4.46, pp. 377–378. -/
theorem transition (b : Base) (hn : 0 < b.val.2) (hs : b.val.2 < 1) :
    (phase (north ⟨b, hn⟩) (south ⟨b, hs⟩)
      ((projection_north ⟨b, hn⟩).trans (projection_south ⟨b, hs⟩).symm)).val =
      ‖b.val.1‖⁻¹ • b.val.1 := by
  let u := phase (north ⟨b, hn⟩) (south ⟨b, hs⟩)
      ((projection_north ⟨b, hn⟩).trans (projection_south ⟨b, hs⟩).symm)
  have eq := congrArg (fun v : Total ↦ v.val.1) (translate_phase (north ⟨b, hn⟩) (south ⟨b, hs⟩)
    ((projection_north ⟨b, hn⟩).trans (projection_south ⟨b, hs⟩).symm))
  change ((√b.val.2 : ℝ) : Q) * u.val = (√(1 - b.val.2))⁻¹ • star (star b.val.1) at eq
  rw [Quaternion.coe_mul_eq_smul, star_star] at eq
  have h : ‖b.val.1‖ = √b.val.2 * √(1 - b.val.2) := by
    rw [← Real.sqrt_mul hn.le, ← b.property, sq_norm, Real.sqrt_sq (norm_nonneg _)]
  change u.val = _
  rw [h, mul_inv_rev, mul_comm, ← smul_smul, ← eq, inv_smul_smul₀ (Real.sqrt_pos.mpr hn).ne']

-- A right quaternionic vector space is a left module over the opposite ring.
abbrev Line := Projectivization Qᵐᵒᵖ (Q × Q)
private lemma pair_ne (v : Total) : v.val ≠ 0 := by
  intro h; have eq := v.property; rw [h] at eq; norm_num at eq

/-- **A unit quaternion pair spans a projective line.** The point $(x,y)$ of the
seven-sphere determines its one-dimensional right quaternionic subspace. Right lines are
represented using the standard projectivization over the opposite ring of $\mathbb H$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.46, p. 378; right-scalar convention here. -/
def line : C(Total, Line) := ⟨fun v ↦ Projectivization.mk _ v.val (pair_ne v),
  Projectivization.continuous_mk continuous_subtype_val pair_ne⟩

private abbrev Punctured := {z : Q × Q // z ≠ 0}
private def length (z : Q × Q) := ‖WithLp.toLp 2 z‖
private lemma length_pos (z : Punctured) : 0 < length z.val := norm_pos_iff.mpr
  (fun h ↦ z.property (congrArg WithLp.ofLp h))
private lemma length_sq (z : Q × Q) : length z ^ 2 = N z.1 + N z.2 := by
  rw [sq_norm, sq_norm]; exact WithLp.prod_norm_sq_eq_of_L2 _
private def unitPair : C(Punctured, Total) := ⟨fun z ↦ ⟨(length z.val)⁻¹ • z.val, by
  change N ((length z.val)⁻¹ • z.val.1) + N ((length z.val)⁻¹ • z.val.2) = 1
  rw [normSq_smul, normSq_smul, ← mul_add, ← length_sq, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (length_pos z).ne')]⟩, by
  apply Continuous.subtype_mk; exact (((continuous_norm.comp (WithLp.prod_continuous_toLp ..)).comp
    continuous_subtype_val).inv₀ (fun z ↦ (length_pos z).ne')).smul continuous_subtype_val⟩
private lemma line_unit (z : Punctured) : line (unitPair z) = Projectivization.mk' Qᵐᵒᵖ z := by
  apply (Projectivization.mk_eq_mk_iff' Qᵐᵒᵖ _ _ _ _).mpr
  refine ⟨MulOpposite.op (((length z.val)⁻¹ : ℝ) : Q), ?_⟩
  apply Prod.ext <;> exact Quaternion.mul_coe_eq_smul ..
private lemma line_quotient : IsQuotientMap line := by
  apply IsQuotientMap.of_comp unitPair.continuous line.continuous
  rw [show line ∘ unitPair = Projectivization.mk' Qᵐᵒᵖ from funext line_unit]
  exact Projectivization.isQuotientMap_mk'

private lemma same_line (v a : Total) : line v = line a ↔ projection v = projection a := by
  change Projectivization.mk _ _ _ = Projectivization.mk _ _ _ ↔ _
  rw [Projectivization.mk_eq_mk_iff']; constructor
  · rintro ⟨c, h⟩
    have hx : a.val.1 * c.unop = v.val.1 := congrArg Prod.fst h
    have hy : a.val.2 * c.unop = v.val.2 := congrArg Prod.snd h
    have hn := v.property; rw [← hx, ← hy, map_mul, map_mul, ← add_mul, a.property, one_mul] at hn
    let u := ofNormOne c.unop hn
    have eq : translate a u = v := Subtype.ext (Prod.ext hx hy)
    exact eq ▸ projection_translate a u
  · intro h; let u := phase a v h.symm
    exact ⟨MulOpposite.op u.val, congrArg Subtype.val (translate_phase a v h.symm)⟩

private def descend : C(Line, Base) :=
  line_quotient.lift projection (fun v a h ↦ (same_line v a).mp h)
private lemma descend_line (v : Total) : descend (line v) = projection v :=
  DFunLike.congr_fun (line_quotient.lift_comp projection (fun a b h ↦ (same_line a b).mp h)) v

/-- **The quaternionic projective line is the base four-sphere.** With the quotient
topology from nonzero quaternion pairs up to common nonzero right scalar, the projective
line is homeomorphic to the sphere $|w|^2=t(1-t)$. The line of a unit pair $(x,y)$ maps
to $(x\bar y, |x|^2)$, so this homeomorphism identifies the spherical Hopf projection
with the actual projectivization map on unit pairs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.46, p. 378, for $\mathbb{HP}^1=S^4$. The explicit
coordinate homeomorphism with right quaternionic lines is derived here. -/
def projectiveLine : Line ≃ₜ Base := by
  have sur : Surjective descend := by
    intro b; obtain ⟨v, rfl⟩ := onto b; exact ⟨line v, descend_line v⟩
  have inj : Injective descend := by
    intro b c; obtain ⟨v, rfl⟩ := line_quotient.surjective b
    obtain ⟨a, rfl⟩ := line_quotient.surjective c
    rw [descend_line, descend_line]; exact (same_line ..).mpr
  have : CompactSpace Total := totalSphere.symm.compactSpace
  have : CompactSpace Line :=
    isCompact_univ_iff.mp (line_quotient.surjective.range_eq ▸ isCompact_range line.continuous)
  have hh := isHomeomorph_iff_continuous_bijective.mpr ⟨descend.continuous, inj, sur⟩
  exact hh.homeomorph descend

@[simp] theorem projectiveLine_line (v : Total) : projectiveLine (line v) = projection v :=
  descend_line v

private def pole : Base := ⟨(0, 1), by norm_num⟩

-- The quaternionic closed ball fills one entire Hopf fiber upstairs.
private def cap : C(closedBall (0 : Q) 1, Total) := ⟨fun x ↦
  ⟨(x.val, ((√(1 - N x.val) : ℝ) : Q)), by
    have hx := mem_closedBall_zero_iff.mp x.2
    have hn : N x.val ≤ 1 := by
      rw [sq_norm]; nlinarith [norm_nonneg x.val]
    change N x.val + N ((√(1 - N x.val) : ℝ) : Q) = 1
    rw [normSq_coe, Real.sq_sqrt (sub_nonneg.mpr hn)]; ring⟩, by
      apply Continuous.subtype_mk
      have h := continuous_normSq.comp (continuous_subtype_val (p := (· ∈ closedBall (0 : Q) 1)))
      exact continuous_subtype_val.prodMk (Quaternion.continuous_coe.comp
        (Real.continuous_sqrt.comp (continuous_const.sub h)))⟩
private lemma cap_boundary (u : Fiber) :
    projection (cap ⟨u.val, sphere_subset_closedBall u.2⟩) = pole := by
  apply Subtype.ext; apply Prod.ext
  · change u.val * star ((√(1 - N u.val) : ℝ) : Q) = 0; rw [norm_one]; simp
  · exact norm_one u

private lemma no_ball_map (r : C(closedBall (0 : Q) 1, Fiber))
    (h : ∀ u : Fiber, r ⟨u.val, sphere_subset_closedBall u.2⟩ = u) : False := by
  let A := linearIsometryEquivTuple
  let fromDisk : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, closedBall (0 : Q) 1) :=
    ⟨fun z ↦ ⟨A.symm z.val, mem_closedBall_zero_iff.mpr (by
      rw [A.symm.norm_map]; exact mem_closedBall_zero_iff.mp z.2)⟩,
      by apply Continuous.subtype_mk; exact A.symm.continuous.comp continuous_subtype_val⟩
  let toSphere : C(Fiber, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun u ↦ ⟨A u.val, mem_sphere_zero_iff_norm.mpr (by
      rw [A.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩,
      by apply Continuous.subtype_mk; exact A.continuous.comp continuous_subtype_val⟩
  let f := toSphere.comp (r.comp fromDisk)
  apply MathlibExt.Topology.FixedPoint.BrouwerWanted.noRetraction_closedBall_onto_sphere (n := 4)
  refine ⟨f, f.continuous, fun z ↦ ?_⟩
  let u : Fiber := ⟨A.symm z.val, mem_sphere_zero_iff_norm.mpr (by
    rw [A.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp z.2)⟩
  change toSphere (r ⟨u.val, sphere_subset_closedBall u.2⟩) = z
  rw [h]; exact Subtype.ext (A.apply_symm_apply z.val)

/-- **No global section of the quaternionic Hopf bundle.** There is no continuous map
from the base four-sphere to the total seven-sphere that is a right inverse of the
quaternionic Hopf projection. In particular the two local sections do not extend to a
global choice of a unit generator for every right quaternionic line.

Source: This nonexistence statement is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.46, p. 378, using the no-retraction theorem, Corollary 2.15, p. 114. -/
theorem no_section : ¬ ∃ s : C(Base, Total), RightInverse s projection := by
  rintro ⟨s, hs⟩
  let k : Fiber := ofNormOne (s pole).val.1 (congrArg (fun b : Base ↦ b.val.2) (hs pole))
  let coord : C(Total, Fiber) := ⟨fun v ↦ phase (s (projection v)) v (hs _),
    continuous_phase (s.continuous.comp projection.continuous) continuous_id _⟩
  let r : C(closedBall (0 : Q) 1, Fiber) := ⟨fun x ↦ k * coord (cap x),
    continuous_const.mul (coord.continuous.comp cap.continuous)⟩
  apply no_ball_map r; intro u
  let v := cap ⟨u.val, sphere_subset_closedBall u.2⟩
  have e : projection v = pole := cap_boundary u
  apply Subtype.ext
  change (s pole).val.1 * pairing (s (projection v)) v = u.val
  rw [← e]; exact (recover (s (projection v)) v (hs _)).1

/-- **The spherical Hopf projection in Euclidean coordinates.** For a unit pair
$(x,y)$ the map to the round four-sphere in $\mathbb H\oplus_2\mathbb R$ is
$(2x\bar y, |x|^2-|y|^2)$. The quaternionic horizontal coordinate uses this order
of multiplication for right projective lines.

Source: This round-sphere formula is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.46, p. 378. -/
theorem sphere_projection (v : Total) : WithLp.ofLp (baseSphere (projection v)).val =
    ((2 : ℝ) • (v.val.1 * star v.val.2), N v.val.1 - N v.val.2) := by
  refine Prod.ext ?_ ?_
  · rfl
  · change 2 * N v.val.1 - 1 = _; linarith [v.property]

/-- **Fibers of the Hopf projection are right-unit torsors.** Two points of the unit
seven-sphere have the same quaternionic Hopf image if and only if a unique unit
quaternion, multiplying both entries on the right, carries the first point to the second.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.46, p. 378, with right scalar multiplication. -/
theorem projection_eq_iff (v a : Total) :
    projection v = projection a ↔ ∃! u, translate v u = a := by
  constructor
  · intro h; refine ⟨phase v a h, translate_phase v a h, ?_⟩
    intro u eq; apply Subtype.ext
    change u.val = pairing v a; rw [← eq, pair_translate]
  · rintro ⟨u, rfl, -⟩; exact (projection_translate v u).symm

/-- **Local trivializations of the quaternionic Hopf projection.** Every point of the
base four-sphere lies in the open base set of a bundle trivialization of the spherical
projection with fiber the unit quaternions. In particular this is a fiber bundle and
not just a map with homeomorphic point inverses.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Examples 4.44–4.46, pp. 377–378. -/
theorem exists_trivialization (b : Base) : ∃ t : Bundle.Trivialization Fiber projection,
    b ∈ t.baseSet := by
  obtain ⟨U, ho, hb, c, hc⟩ := locally_trivial b
  let q (x : projection ⁻¹' U) : U := ⟨projection x.val, x.2⟩
  let d : Bundle.Trivialization Fiber q := {
    toOpenPartialHomeomorph := c.symm.toOpenPartialHomeomorph
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := by ext; simp [q]
    target_eq := by ext; simp
    proj_toFun := by
      intro x _; obtain ⟨⟨u, y⟩, rfl⟩ := c.surjective x
      apply Subtype.ext; change (c.symm (c (u, y))).1.val = projection (c (u, y)).val
      rw [c.symm_apply_apply, hc] }
  let d' : Bundle.Trivialization Fiber (fun x : projection ⁻¹' U ↦ projection x.val) :=
    d.codExtend ho ⟨b, hb⟩
  refine ⟨d'.domExtend (ho.preimage projection.continuous), ?_⟩
  change b ∈ Subtype.val '' (univ : Set U); exact ⟨⟨b, hb⟩, trivial, rfl⟩

end QuaternionicHopf

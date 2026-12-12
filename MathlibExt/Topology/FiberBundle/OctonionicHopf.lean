/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The octonionic Hopf sphere bundle

Quaternions doubled with the Cayley–Dickson multiplication give a real eight-dimensional
normed space with multiplicative norm. The right inverse identities, not a group action,
provide the fiber coordinates for the map from the fifteen-sphere to the eight-sphere.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.2, Example 4.47, printed pp. 378–379.
-/

public noncomputable section
open Quaternion Metric Set Function Topology
namespace OctonionicHopf
local notation "Q" => ℍ[ℝ]
local notation "N" => Quaternion.normSq (R := ℝ)

/-- **The Euclidean octonion coordinates.** An octonion is modeled by two real
quaternions $(a,b)$, with squared norm $|a|^2+|b|^2$. Multiplication below is the
Cayley–Dickson multiplication, not componentwise quaternion multiplication.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, pp. 378–379. -/
abbrev O := WithLp 2 (Q × Q)

/-- **Cayley–Dickson multiplication for the octonionic Hopf bundle.** The product
of quaternion pairs $(a,b)$ and $(c,d)$ is $(ac-\bar d b,b\bar c+da)$. The order of
all quaternion factors is part of this convention.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, printed p. 378. -/
@[expose] def times (u v : O) : O := WithLp.toLp 2
  (u.fst * v.fst - star v.snd * u.snd, u.snd * star v.fst + v.snd * u.fst)

@[expose] def conj (u : O) : O := WithLp.toLp 2 (star u.fst, -u.snd)
private def identity : O := WithLp.toLp 2 (1, 0)
private lemma star_star' (x : O) : conj (conj x) = x := by
  apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> simp [conj]
private lemma star_times (x y : O) : conj (times x y) = times (conj y) (conj x) := by
  apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> simp [conj, times, add_comm]
private lemma sum_sq (x : O) : ‖x‖ ^ 2 = N x.fst + N x.snd := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_eq_norm_mul_self, sq, sq]
/-- **The octonion norm is multiplicative.** For any octonions in the quaternion-pair
model, the Euclidean length of their Cayley–Dickson product is the product of their
lengths. This identity is for the nonassociative product.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, p. 379, identity (3). -/
theorem norm_times (x y : O) : ‖times x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [mul_pow, sum_sq, normSq_def', ← add_assoc]
  rw [sum_eight_sq_mul_sum_eight_sq]
  repeat' apply congrArg₂ (· + ·)
  all_goals
    apply congrArg (· ^ (2 : ℕ))
    simp [times]
    ring

private lemma norm_conj (x : O) : ‖conj x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sum_sq, sum_sq]; change N (star _) + N (-_) = _; rw [normSq_star, normSq_neg]
private lemma unit_l (x : O) : times identity x = x := by
  apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> simp [times, identity]
private lemma unit_r (x : O) : times x identity = x := by
  apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> simp [times, identity]
private lemma c_times : Continuous (fun p : O × O ↦ times p.1 p.2) := by unfold times; fun_prop
private lemma c_conj : Continuous conj := by unfold conj; fun_prop
private lemma times_smul_left (r : ℝ) (x y : O) : times (r • x) y = r • times x y := by
  apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;>
    simp [times, smul_sub, smul_add]
private lemma times_smul_right (r : ℝ) (x y : O) : times x (r • y) = r • times x y := by
  apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;>
    simp [times, smul_sub, smul_add]
private lemma conj_smul (r : ℝ) (x : O) : conj (r • x) = r • conj x := by
  apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> simp [conj]

/-- **Right inverse identities for Cayley–Dickson multiplication.** For octonions $x,y$,
$(x\bar y)y=|y|^2 x$ and $(xy)\bar y=|y|^2 x$, with the parentheses as written.
In particular right multiplication by a unit octonion has inverse right multiplication
by its conjugate, without any hypothesis of associativity.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, p. 379, identities (2) and (5). -/
theorem right_inverse_pair (x y : O) : times (times x (conj y)) y = (‖y‖ ^ 2) • x ∧
    times (times x y) (conj y) = (‖y‖ ^ 2) • x := by
  suffices h : ∀ z : O, times (times x (conj z)) z = (‖z‖ ^ 2) • x from
    ⟨h y, by simpa only [star_star', norm_conj] using h (conj y)⟩
  intro z; rw [sum_sq, add_smul]; apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext
  · change (x.fst * star z.fst - star (-z.snd) * x.snd) * z.fst -
      star z.snd * (x.snd * star (star z.fst) + (-z.snd) * x.fst) = _
    simp only [star_neg, neg_mul, sub_neg_eq_add, add_mul, star_star, mul_add, mul_neg, ← mul_assoc]
    change _ = N z.fst • x.fst + N z.snd • x.fst
    rw [mul_assoc x.fst, star_mul_self, star_mul_self, Quaternion.mul_coe_eq_smul,
      Quaternion.coe_mul_eq_smul]; abel
  · change (x.snd * star (star z.fst) + (-z.snd) * x.fst) * star z.fst +
      z.snd * (x.fst * star z.fst - star (-z.snd) * x.snd) = _
    simp only [star_neg, neg_mul, sub_neg_eq_add, add_mul, star_star, mul_add, ← mul_assoc]
    change _ = N z.fst • x.snd + N z.snd • x.snd
    rw [mul_assoc x.snd, self_mul_star, self_mul_star, Quaternion.mul_coe_eq_smul,
      Quaternion.coe_mul_eq_smul]; abel

-- These are the round spheres, using the Euclidean (L²) product norm throughout.
abbrev UnitO := sphere (0 : O) 1
abbrev Domain := sphere (0 : WithLp 2 (O × O)) 1
abbrev Target := sphere (0 : WithLp 2 (O × ℝ)) 1

private lemma unit_norm (u : UnitO) : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
private lemma domain_norm (z : Domain) : ‖z.val.fst‖ ^ 2 + ‖z.val.snd‖ ^ 2 = 1 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2, mem_sphere_zero_iff_norm.mp z.property]; norm_num
private lemma unit_id : ‖identity‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp; rw [sum_sq]; norm_num [identity]

/-- **The unit octonions form an H-space.** The Cayley–Dickson product restricts to a
continuous multiplication on the round seven-sphere with strict two-sided identity
$(1,0)$. This supplies an H-space structure, not a group structure.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, pp. 281–282 (the unit octonions as an H-space), and
Example 4.47, pp. 378–379 (quaternion-pair multiplication and norm). -/
@[instance_reducible] def sphereHSpace : HSpace UnitO := by
  letI : MulOneClass UnitO := {
    one := ⟨identity, mem_sphere_zero_iff_norm.mpr unit_id⟩
    mul := fun u v ↦ ⟨times u.val v.val, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_times, unit_norm, unit_norm, mul_one])⟩
    one_mul := fun u ↦ Subtype.ext (unit_l u.val)
    mul_one := fun u ↦ Subtype.ext (unit_r u.val) }
  letI : ContinuousMul UnitO := ⟨(c_times.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  exact IsTopologicalGroup.toHSpace UnitO

-- Half-size affine coordinates (w,t) of the target; the round point is (2w,2t−1).
private def w (b : Target) : O := (1 / 2 : ℝ) • b.val.fst
private def t (b : Target) : ℝ := (b.val.snd + 1) / 2
private lemma relation (b : Target) : ‖w b‖ ^ 2 = t b * (1 - t b) := by
  have eq := WithLp.prod_norm_sq_eq_of_L2 b.val
  rw [mem_sphere_zero_iff_norm.mp b.property, Real.norm_eq_abs, sq_abs] at eq
  simp only [w, t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  nlinarith
private lemma base_ext {a b : Target} (hw : w a = w b) (ht : t a = t b) : a = b := by
  apply Subtype.ext; apply (WithLp.equiv 2 (O × ℝ)).injective; apply Prod.ext
  · have e := congrArg (fun u : O ↦ (2 : ℝ) • u) hw
    simpa [w, smul_smul] using e
  · change a.val.snd = b.val.snd; unfold t at ht; linarith
private lemma make_mem {x y : O} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    WithLp.toLp 2 (x, y) ∈ sphere (0 : WithLp 2 (O × O)) 1 := by
  apply mem_sphere_zero_iff_norm.mpr; apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖x‖ ^ 2 + ‖y‖ ^ 2 = _; simpa using h

/-- **The round octonionic Hopf projection.** For $|x|^2+|y|^2=1$, the pair
$(2(x\bar y),2|y|^2-1)$ is a point of the unit eight-sphere in $\mathbb O\oplus\mathbb R$.
It depends continuously on the point of the unit fifteen-sphere, including when $y=0$.
The height sign is chosen so that the chart excluding $y=0$ has affine coordinate
$x y^{-1}$.

Source: This polynomial, round-sphere form is derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.47, pp. 378–379 (ratio projection). -/
def hopf : C(Domain, Target) := ⟨fun z ↦ ⟨WithLp.toLp 2
  ((2 : ℝ) • times z.val.fst (conj z.val.snd), 2 * ‖z.val.snd‖ ^ 2 - 1), by
    apply mem_sphere_zero_iff_norm.mpr; apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖(2 : ℝ) • _‖ ^ 2 + ‖2 * ‖z.val.snd‖ ^ 2 - 1‖ ^ 2 = _
    rw [norm_smul, norm_times, norm_conj, Real.norm_eq_abs (2 : ℝ), abs_of_pos (by norm_num),
      Real.norm_eq_abs, sq_abs]
    have H := domain_norm z; nlinarith [congrArg (fun r : ℝ ↦ r * (4 * ‖z.val.snd‖ ^ 2)) H]⟩, by
  apply Continuous.subtype_mk; apply (WithLp.prod_continuous_toLp ..).comp
  have cx : Continuous (fun z : Domain ↦ z.val.fst) := by fun_prop
  have cy : Continuous (fun z : Domain ↦ z.val.snd) := by fun_prop
  exact ((c_times.comp (cx.prodMk (c_conj.comp cy))).const_smul (2 : ℝ)).prodMk
    ((continuous_const.mul (cy.norm.pow 2)).sub continuous_const)⟩

theorem hopf_apply (z : Domain) : WithLp.ofLp (hopf z).val =
    ((2 : ℝ) • times z.val.fst (conj z.val.snd), 2 * ‖z.val.snd‖ ^ 2 - 1) := by
  unfold hopf; rfl

private lemma w_hopf (z : Domain) : w (hopf z) = times z.val.fst (conj z.val.snd) := by
  change (1 / 2 : ℝ) • ((2 : ℝ) • _) = _; rw [smul_smul]; norm_num
private lemma t_hopf (z : Domain) : t (hopf z) = ‖z.val.snd‖ ^ 2 := by
  change (2 * ‖z.val.snd‖ ^ 2 - 1 + 1) / 2 = _; ring
private lemma cw : Continuous w := by unfold w; fun_prop
private lemma ct : Continuous t := by unfold t; fun_prop

-- On a hemisphere use the length of the second coordinate and its unit direction.
private abbrev U : Set Target := {b | 0 < t b}
private def radius (b : U) := √(t b.val)
private lemma radius_pos (b : U) : 0 < radius b := Real.sqrt_pos.mpr b.2
private lemma radius_sq (b : U) : radius b ^ 2 = t b.val := Real.sq_sqrt (le_of_lt b.2)
private def build (b : U) (u : UnitO) : Domain :=
  ⟨WithLp.toLp 2 ((radius b)⁻¹ • times (w b.val) u.val, radius b • u.val), make_mem (by
    rw [norm_smul, norm_times, norm_smul, unit_norm, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (radius_pos b), abs_of_pos (inv_pos.mpr (radius_pos b)),
      mul_pow, inv_pow, radius_sq, relation]
    field_simp [(show 0 < t b.val from b.2).ne']; ring)⟩
private lemma hopf_build (b : U) (u : UnitO) : hopf (build b u) = b.val := by
  apply base_ext
  · rw [w_hopf]; change times ((radius b)⁻¹ • times (w b.val) u.val) (conj (radius b • u.val)) = _
    rw [conj_smul, times_smul_left, times_smul_right, (right_inverse_pair ..).2, unit_norm]
    simp [smul_smul, (radius_pos b).ne']
  · rw [t_hopf]; change ‖radius b • u.val‖ ^ 2 = _
    rw [norm_smul, unit_norm, mul_one, Real.norm_eq_abs, abs_of_pos (radius_pos b), radius_sq]
private def readUnit (z : hopf ⁻¹' U) : UnitO :=
  ⟨NormedSpace.normalize z.val.val.snd, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (by
    have h : 0 < t (hopf z.val) := z.2
    rwa [t_hopf, sq_pos_iff, norm_ne_zero_iff] at h))⟩
private lemma build_read (z : hopf ⁻¹' U) : build ⟨hopf z.val, z.2⟩ (readUnit z) = z.val := by
  let b : U := ⟨hopf z.val, z.2⟩
  have r : radius b = ‖z.val.val.snd‖ := by
    change √(t (hopf z.val)) = _; rw [t_hopf, Real.sqrt_sq (norm_nonneg _)]
  have hn : ‖z.val.val.snd‖ ≠ 0 := r ▸ (radius_pos b).ne'
  apply Subtype.ext; apply (WithLp.equiv 2 (O × O)).injective; apply Prod.ext
  · change (radius b)⁻¹ • times (w (hopf z.val)) ((‖z.val.val.snd‖)⁻¹ • z.val.val.snd) = _
    rw [r, w_hopf, times_smul_right, (right_inverse_pair ..).1, smul_smul, smul_smul]
    rw [show ‖z.val.val.snd‖⁻¹ * ‖z.val.val.snd‖⁻¹ * ‖z.val.val.snd‖ ^ 2 = 1 by field_simp,
      one_smul]; rfl
  · change radius b • ((‖z.val.val.snd‖)⁻¹ • z.val.val.snd) = _; rw [r, smul_inv_smul₀ hn]; rfl

private def firstChart : U × UnitO ≃ₜ hopf ⁻¹' U where
  toFun p := ⟨build p.1 p.2, show 0 < t (hopf _) by rw [hopf_build]; exact p.1.property⟩
  invFun z := (⟨hopf z.val, z.property⟩, readUnit z)
  right_inv z := Subtype.ext (build_read z)
  left_inv := by
    rintro ⟨b, u⟩; apply Prod.ext
    · exact Subtype.ext (hopf_build b u)
    · apply Subtype.ext
      change ‖radius b • u.val‖⁻¹ • (radius b • u.val) = u.val
      exact (NormedSpace.normalize_smul_of_pos (radius_pos b) u.val).trans
        (NormedSpace.normalize_eq_self_of_norm_eq_one (unit_norm u))
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    apply (WithLp.prod_continuous_toLp ..).comp
    have h : Continuous (fun p : U × UnitO ↦ radius p.1) :=
      Real.continuous_sqrt.comp (ct.comp (continuous_subtype_val.comp continuous_fst))
    have u : Continuous (fun p : U × UnitO ↦ p.2.val) := continuous_subtype_val.comp continuous_snd
    have W := cw.comp (continuous_subtype_val.comp (continuous_fst (X := U) (Y := UnitO)))
    have ir := h.inv₀ (fun p ↦ (radius_pos p.1).ne')
    exact (ir.smul (c_times.comp (W.prodMk u))).prodMk (h.smul u)
  continuous_invFun := by
    apply Continuous.prodMk ((hopf.continuous.comp continuous_subtype_val).subtype_mk _)
    apply Continuous.subtype_mk
    have cy : Continuous (fun z : hopf ⁻¹' U ↦ z.val.val.snd) := by fun_prop
    exact (cy.norm.inv₀ (fun z ↦ by
      have h : 0 < t (hopf z.val) := z.2; rw [t_hopf] at h
      intro eq; simp [eq] at h)).smul cy

-- Swapping the domain entries conjugates the horizontal base coordinate and reverses height.
private def flipD : Domain ≃ₜ Domain :=
  let e := LinearIsometryEquiv.withLpProdComm 2 ℝ O O
  e.toHomeomorph.subtype fun x ↦ by
    change x ∈ sphere (0 : WithLp 2 (O × O)) 1 ↔ e x ∈ sphere 0 1
    simp only [mem_sphere_zero_iff_norm, e.norm_map]
private def flipBVal (z : Target) : Target := ⟨WithLp.toLp 2 (conj z.val.fst, -z.val.snd), by
  apply mem_sphere_zero_iff_norm.mpr; apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖conj z.val.fst‖ ^ 2 + ‖ - z.val.snd‖ ^ 2 = _
  rw [norm_conj, norm_neg, ← WithLp.prod_norm_sq_eq_of_L2, mem_sphere_zero_iff_norm.mp z.2]⟩
private lemma flipBVal_twice (z : Target) : flipBVal (flipBVal z) = z := by
  apply Subtype.ext; apply (WithLp.equiv 2 (O × ℝ )).injective
  exact Prod.ext (star_star' _) (neg_neg _)
private lemma c_flipB : Continuous flipBVal := by
  apply Continuous.subtype_mk; apply (WithLp.prod_continuous_toLp ..).comp
  apply Continuous.prodMk (c_conj.comp (by fun_prop)); fun_prop
private lemma t_flip (z : Target) : t (flipBVal z) = 1 - t z := by
  change (-z.val.snd + 1) / 2 = 1 - (z.val.snd + 1) / 2; ring
private lemma w_flip (z : Target) : w (flipBVal z) = conj (w z) := (conj_smul ..).symm
private lemma hopf_flip (z : Domain) : hopf (flipD z) = flipBVal (hopf z) := by
  apply base_ext
  · rw [w_hopf, w_flip, w_hopf, star_times, star_star']; rfl
  · rw [t_hopf, t_flip, t_hopf]
    change ‖z.val.fst‖ ^ 2 = 1 - ‖z.val.snd‖ ^ 2; linarith [domain_norm z]
private abbrev V : Set Target := {b | t b < 1}
private lemma inU_flip {z : Target} (h : z ∈ V) : flipBVal z ∈ U := by
  change 0 < t _; rw [t_flip]; exact sub_pos.mpr h
private lemma inV_flip {z : Target} (h : z ∈ U) : flipBVal z ∈ V := by
  change t _ < 1; rw [t_flip]; exact sub_lt_self _ h
private def swapOpen : V ≃ₜ U where
  toFun z := ⟨flipBVal z.val, inU_flip z.property⟩
  invFun z := ⟨flipBVal z.val, inV_flip z.property⟩
  left_inv z := Subtype.ext (flipBVal_twice _)
  right_inv z := Subtype.ext (flipBVal_twice _)
  continuous_toFun := by apply Continuous.subtype_mk; exact c_flipB.comp continuous_subtype_val
  continuous_invFun := by apply Continuous.subtype_mk; exact c_flipB.comp continuous_subtype_val
private def swapPre : hopf ⁻¹' U ≃ₜ hopf ⁻¹' V where
  toFun z := ⟨flipD z.val, by change hopf (flipD _) ∈ V; rw [hopf_flip]; exact inV_flip z.property⟩
  invFun z := ⟨flipD z.val, by change hopf (flipD _) ∈ U; rw [hopf_flip]; exact inU_flip z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk; exact flipD.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk; exact flipD.continuous.comp continuous_subtype_val
private def otherChart :=
  (swapOpen.prodCongr (Homeomorph.refl UnitO)).trans (firstChart.trans swapPre)

/-- **Two product charts for the octonionic Hopf bundle.** The map from the round
fifteen-sphere to the round eight-sphere is locally a product with the unit octonions,
the round seven-sphere. Over each chart, the first product coordinate is the value of
the given projection. No group action on the total space is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, pp. 378–379, in round coordinates here. -/
theorem local_products (b : Target) : ∃ A : Set Target, IsOpen A ∧ b ∈ A ∧
    ∃ h : A × UnitO ≃ₜ hopf ⁻¹' A, ∀ a u, hopf (h (a, u)).val = a.val := by
  by_cases hb : 0 < t b
  · exact ⟨U, isOpen_lt continuous_const ct, hb, firstChart, hopf_build⟩
  · refine ⟨V, isOpen_lt ct continuous_const, (by change t b < 1; linarith), otherChart, ?_⟩
    intro a u; change hopf (flipD (build (swapOpen a) u)) = a.val
    rw [hopf_flip, hopf_build]; exact flipBVal_twice _

-- Recover the spherical chart E∪{∞} and the actual octonionic ratio, not just an
-- unspecified identification of the compactified plane with a sphere.
private def mass (q : O) : ℝ := (1 + ‖q‖ ^ 2)⁻¹
private lemma mass_pos (q : O) : 0 < mass q := by unfold mass; positivity
private abbrev A := WithLp 2 (O × ℝ)
private def pole : Target := ⟨WithLp.toLp 2 ((0 : O), (-1 : ℝ)), by
  apply mem_sphere_zero_iff_norm.mpr; apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖(0 : O)‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2 = _; norm_num⟩
private lemma pole_t : t pole = 0 := by change ((-1 : ℝ) + 1) / 2 = 0; norm_num
private lemma pole_w : w pole = 0 := by change (1 / 2 : ℝ) • (0 : O) = 0; exact smul_zero _
private lemma not_u {b : Target} : b ∉ U ↔ b = pole := by
  constructor
  · intro h
    have r := relation b
    have hn : t b ≤ 0 := le_of_not_gt h
    have tz : t b = 0 := by nlinarith only [r, sq_nonneg ‖w b‖, sq_nonneg (t b), hn]
    apply base_ext
    · rw [pole_w]; apply norm_eq_zero.mp; rw [tz] at r; nlinarith
    · exact tz.trans pole_t.symm
  · rintro rfl; change ¬0 < t pole; rw [pole_t]; exact lt_irrefl _

private lemma hor (z : A) : z ∈ (ℝ ∙ pole.val)ᗮ ↔ z.snd = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, WithLp.prod_inner_apply]; simp [pole]
private def horizontal : O ≃ₜ (ℝ ∙ pole.val)ᗮ where
  toFun q := ⟨WithLp.toLp 2 ((2:ℝ) • q, 0), (hor _).mpr rfl⟩
  invFun w := (1/2:ℝ) • w.val.fst
  left_inv q := by change (1/2:ℝ) • ((2:ℝ) • q) = q; rw [smul_smul];norm_num
  right_inv z := by
    apply Subtype.ext; apply (WithLp.equiv 2 (O × ℝ)).injective; apply Prod.ext
    · change (2:ℝ) • ((1/2:ℝ) • z.val.fst) = _; rw [smul_smul];norm_num
    · exact ((hor _).mp z.2).symm
  continuous_toFun := by apply Continuous.subtype_mk;fun_prop
  continuous_invFun := by fun_prop
private def compactModel := horizontal.onePointCongr.trans
  (onePointHyperplaneHomeoUnitSphere (mem_sphere_zero_iff_norm.mp pole.2))
private abbrev finiteVal (q : O) : Target := compactModel (q : OnePoint O)
private lemma finiteVal_pair (q : O) : WithLp.ofLp (finiteVal q).val =
    ((2 * (1 + ‖q‖ ^ 2)⁻¹) • q, 2 * (1 + ‖q‖ ^ 2)⁻¹ - 1) := by
  change WithLp.ofLp ((stereoInvFun (mem_sphere_zero_iff_norm.mp pole.2) (horizontal q) : A)) = _
  rw [stereoInvFun_apply]
  have h : ‖(horizontal q).val‖ ^ 2 = 4 * ‖q‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖(2:ℝ) • q‖ ^ 2 + ‖(0:ℝ)‖ ^ 2 = _
    rw [norm_smul];norm_num;ring
  change ‖horizontal q‖ ^ 2 = _ at h
  rw [h]; apply Prod.ext
  · change (4 * ‖q‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • ((2:ℝ) • q) + (4 * ‖q‖ ^ 2 - 4) • (0:O)) = _
    rw [smul_zero,add_zero,smul_smul,smul_smul];congr 1;field_simp; ring
  · change (4 * ‖q‖ ^ 2 + 4)⁻¹ * (4 * 0 + (4 * ‖q‖ ^ 2 - 4) * (-1)) = _
    field_simp; ring
private lemma finite_w (q : O) : w (finiteVal q) = mass q • q := by
  have h := congrArg Prod.fst (finiteVal_pair q)
  change (finiteVal q).val.fst = (2 * mass q) • q at h
  unfold w; rw [h,smul_smul]; congr 1; ring
private lemma finite_t (q : O) : t (finiteVal q) = mass q := by
  have h := congrArg Prod.snd (finiteVal_pair q)
  change (finiteVal q).val.snd = 2 * mass q - 1 at h
  unfold t; rw [h]; ring
private def coords : O ≃ₜ U where
  toFun q := ⟨finiteVal q, by change 0 < t (finiteVal q); rw [finite_t]; exact mass_pos q⟩
  invFun b := (t b.val)⁻¹ • w b.val
  left_inv q := by
    change (t _)⁻¹ • w _ = q; rw [finite_w, finite_t, inv_smul_smul₀ (mass_pos q).ne']
  right_inv b := by
    obtain ⟨q, hq⟩ := compactModel.surjective b.val
    cases q using OnePoint.rec with
    | infty => exact ((not_u.mpr hq.symm) b.2).elim
    | coe q =>
      change finiteVal q = b.val at hq
      apply Subtype.ext
      change finiteVal ((t b.val)⁻¹ • w b.val) = b.val
      rw [← hq, finite_t, finite_w, inv_smul_smul₀ (mass_pos q).ne']
  continuous_toFun := (compactModel.continuous.comp OnePoint.continuous_coe).subtype_mk (fun q ↦
    show 0 < t (finiteVal q) by rw [finite_t]; exact mass_pos q)
  continuous_invFun := by
    have ir := (ct.comp continuous_subtype_val).inv₀ (fun b : U ↦ (show 0 < t b.val from b.2).ne')
    exact ir.smul (cw.comp continuous_subtype_val)
/-- **Compactified octonion coordinates on the eight-sphere.** In the round coordinates
$(2w,2t-1)$, the chart $t>0$ has finite coordinate $w/t$. The remaining point is the
pole $(0,-1)$, corresponding to infinity in the one-point compactification of the
real eight-dimensional octonion space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, p. 378. The explicit round-coordinate change is
derived here for the indicated sign of the height. -/
def compactified : OnePoint O ≃ₜ Target := compactModel

/-- **The octonion ratio formula for the Hopf projection.** For a unit pair $(x,y)$ with
$y\ne0$, its projection in compactified octonion coordinates is $x y^{-1}$, i.e.
$|y|^{-2}(x\bar y)$. When $y=0$ the value is infinity. The factor $|y|^{-2}$ is a real scalar.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, pp. 378–379. -/
theorem ratio (z : Domain) :
    (z.val.snd ≠ 0 → compactified.symm (hopf z) =
      ((‖z.val.snd‖ ^ 2)⁻¹ • times z.val.fst (conj z.val.snd) : O)) ∧
    (z.val.snd = 0 → compactified.symm (hopf z) = OnePoint.infty) := by
  constructor
  · intro hy
    have hb : hopf z ∈ U := by
      change 0 < t _; rw [t_hopf]; exact sq_pos_of_pos (norm_pos_iff.mpr hy)
    let b : U := ⟨hopf z, hb⟩
    have eq : compactified ((coords.symm b : O) : OnePoint O) = hopf z :=
      congrArg Subtype.val (coords.apply_symm_apply b)
    have hcoord : coords.symm b = (‖z.val.snd‖ ^ 2)⁻¹ • times z.val.fst (conj z.val.snd) := by
      change (t (hopf z))⁻¹ • w (hopf z) = _; rw [t_hopf, w_hopf]
    exact (compactified.symm_apply_eq.mpr eq.symm).trans (congrArg OnePoint.some hcoord)
  · intro hy; apply compactified.symm_apply_eq.mpr
    apply not_u.mp; change ¬0 < t (hopf z); rw [t_hopf, hy, norm_zero]; norm_num

-- The coordinates for the two source opens are symmetric in x and y.
private lemma second_open : hopf ⁻¹' U = {z : Domain | z.val.snd ≠ 0} := by
  ext z; change 0 < t (hopf z) ↔ _; rw [t_hopf, sq_pos_iff, norm_ne_zero_iff]; rfl
private lemma first_open : hopf ⁻¹' V = {z : Domain | z.val.fst ≠ 0} := by
  ext z; change t (hopf z) < 1 ↔ _; rw [t_hopf, ← sub_pos]
  have h : 1 - ‖z.val.snd‖ ^ 2 = ‖z.val.fst‖ ^ 2 := by linarith [domain_norm z]
  rw [h, sq_pos_iff, norm_ne_zero_iff]; rfl

/-- **Finite affine chart of the octonionic Hopf bundle.** Over the complement of
$y=0$ a point is specified by its ratio $q=x y^{-1}$ and its unit second coordinate
$u=y/|y|$. Its inverse parametrization is $(q,u)\mapsto(r(qu),ru)$, where
$r=1/\sqrt{1+|q|^2}$. The order $qu$ is fixed; $u$ varies over all unit octonions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, pp. 378–379. -/
def finiteChart : O × UnitO ≃ₜ {z : Domain // z.val.snd ≠ 0} :=
  (coords.prodCongr (Homeomorph.refl UnitO)).trans (firstChart.trans (.setCongr second_open))

theorem finiteChart_apply (q : O) (u : UnitO) :
    WithLp.ofLp (finiteChart (q, u)).val.val =
      (√((1 + ‖q‖ ^ 2)⁻¹) • times q u.val, √((1 + ‖q‖ ^ 2)⁻¹) • u.val) := by
  let b := coords q
  have hr : radius b = √((1 + ‖q‖ ^ 2)⁻¹) := congrArg Real.sqrt (finite_t q)
  apply Prod.ext
  · change (radius b)⁻¹ • times (w (finiteVal q)) u.val = _
    rw [finite_w, times_smul_left, smul_smul, ← hr]; congr 1
    have h : mass q = radius b ^ 2 := (finite_t q).symm.trans (radius_sq b).symm
    rw [h]; field_simp [(radius_pos b).ne']
  · change radius b • u.val = _; rw [hr]

theorem finiteChart_proj (q : O) (u : UnitO) : hopf (finiteChart (q, u)).val = compactified q :=
  hopf_build (coords q) u

/-- **The chart at infinity for the octonionic Hopf bundle.** Over $x\ne0$ the affine
coordinate is $q'=y x^{-1}$ and the phase is $u'=x/|x|$. In these coordinates the
pair is $(ru',r(q'u'))$ with $r=1/\sqrt{1+|q'|^2}$. This includes the full fiber over
infinity at $q'=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, pp. 378–379, reparametrizing the other base
chart by the inverse affine coordinate. -/
def infinityChart : O × UnitO ≃ₜ {z : Domain // z.val.fst ≠ 0} :=
  (coords.prodCongr (Homeomorph.refl UnitO)).trans
    ((firstChart.trans swapPre).trans (.setCongr first_open))

theorem infinityChart_apply (q : O) (u : UnitO) :
    WithLp.ofLp (infinityChart (q, u)).val.val =
      (√((1 + ‖q‖ ^ 2)⁻¹) • u.val, √((1 + ‖q‖ ^ 2)⁻¹) • times q u.val) :=
  congrArg Prod.swap (finiteChart_apply q u)

theorem finiteChart_read (z : {z : Domain // z.val.snd ≠ 0}) :
    (finiteChart.symm z).1 = (‖z.val.val.snd‖ ^ 2)⁻¹ • times z.val.val.fst (conj z.val.val.snd) ∧
    (finiteChart.symm z).2.val = ‖z.val.val.snd‖⁻¹ • z.val.val.snd := by
  refine ⟨?_, rfl⟩
  change (t (hopf z.val))⁻¹ • w (hopf z.val) = _; rw [t_hopf, w_hopf]

theorem infinityChart_read (z : {z : Domain // z.val.fst ≠ 0}) :
    (infinityChart.symm z).1 = (‖z.val.val.fst‖ ^ 2)⁻¹ • times z.val.val.snd (conj z.val.val.fst) ∧
    (infinityChart.symm z).2.val = ‖z.val.val.fst‖⁻¹ • z.val.val.fst := by
  exact finiteChart_read ⟨flipD z.val, z.property⟩

-- Multiplication on both entries preserves the ambient sphere, but need not preserve a fiber.
def shiftPair (z : Domain) (v : UnitO) : Domain :=
  ⟨WithLp.toLp 2 (times z.val.fst v.val, times z.val.snd v.val), make_mem (by
    rw [norm_times, norm_times, unit_norm, mul_one, mul_one]; exact domain_norm z)⟩
private def unitTimes (u v : UnitO) : UnitO := ⟨times u.val v.val,
  mem_sphere_zero_iff_norm.mpr (by rw [norm_times, unit_norm, unit_norm, mul_one])⟩

/-- **When common right multiplication preserves an octonionic Hopf fiber.** Start
at finite slope $q$ with unit second coordinate $u$, and right multiply both entries by
one unit octonion $v$. The new pair has the same projection if and only if
$(qu)v=q(uv)$. In particular it is not enough merely to preserve the two norms.

Source: This criterion is derived here from the charts and nonassociative multiplication
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, pp. 378–379. -/
theorem common_right_iff (q : O) (u v : UnitO) :
    hopf (shiftPair (finiteChart (q, u)).val v) = compactified q ↔
      times (times q u.val) v.val = times q (times u.val v.val) := by
  let a := (finiteChart (q, u)).val
  let c := (finiteChart (q, unitTimes u v)).val
  let z := shiftPair a v
  let r : ℝ := √((1 + ‖q‖ ^ 2)⁻¹)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (mass_pos q)).ne'
  have ax : a.val.fst = r • times q u.val := congrArg Prod.fst (finiteChart_apply q u)
  have ay : a.val.snd = r • u.val := congrArg Prod.snd (finiteChart_apply q u)
  have cx : c.val.fst = r • times q (times u.val v.val) :=
    congrArg Prod.fst (finiteChart_apply q (unitTimes u v))
  have cy : c.val.snd = r • times u.val v.val :=
    congrArg Prod.snd (finiteChart_apply q (unitTimes u v))
  have zx : z.val.fst = r • times (times q u.val) v.val := by
    change times a.val.fst v.val = _; rw [ax, times_smul_left]
  have zy : z.val.snd = c.val.snd := by
    change times a.val.snd v.val = _; rw [ay, times_smul_left, cy]
  have hc : hopf c = compactified q := finiteChart_proj ..
  constructor
  · intro eq
    have hz : hopf z ∈ U := (eq.trans hc.symm) ▸ (firstChart (coords q, unitTimes u v)).property
    let zz : hopf ⁻¹' U := ⟨z, hz⟩
    let cc := firstChart (coords q, unitTimes u v)
    have same : firstChart.symm zz = firstChart.symm cc := by
      apply Prod.ext
      · exact Subtype.ext (eq.trans hc.symm)
      · apply Subtype.ext; change ‖z.val.snd‖⁻¹ • z.val.snd = ‖c.val.snd‖⁻¹ • c.val.snd; rw [zy]
    have X := congrArg (fun d : hopf ⁻¹' U ↦ d.val.val.fst) (firstChart.symm.injective same)
    change z.val.fst = c.val.fst at X; rw [zx, cx] at X
    exact (smul_right_injective _ hr) X
  · intro assoc
    have eq : z = c := Subtype.ext ((WithLp.equiv 2 (O × O)).injective (Prod.ext
      (zx.trans ((congrArg (fun k : O ↦ r • k) assoc).trans cx.symm)) zy))
    exact (congrArg hopf eq).trans hc

/-- **Overlap change of the two octonionic Hopf charts.** For a nonzero finite slope
$q$ and a unit second coordinate $u$, the other chart has slope $\bar q/|q|^2$ and unit
first coordinate $(qu)/|q|$. The parentheses in the fiber formula specify a single
left multiplication, not an action of a group of unit octonions.

Source: This overlap formula is derived here from the two local trivializations in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, pp. 378–379. -/
theorem overlap (q : O) (hq : q ≠ 0) (u : UnitO) :
    let z := (finiteChart (q, u)).val
    ∃ h : z.val.fst ≠ 0,
      (infinityChart.symm ⟨z, h⟩).1 = (‖q‖ ^ 2)⁻¹ • conj q ∧
      (infinityChart.symm ⟨z, h⟩).2.val = ‖q‖⁻¹ • times q u.val := by
  intro z; let r : ℝ := √(mass q)
  have hr : 0 < r := Real.sqrt_pos.mpr (mass_pos q)
  have hx : z.val.fst = r • times q u.val := congrArg Prod.fst (finiteChart_apply ..)
  have hn : ‖z.val.fst‖ = r * ‖q‖ := by
    rw [hx, norm_smul, norm_times, unit_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hq' := norm_pos_iff.mpr hq
  have xne : z.val.fst ≠ 0 := norm_pos_iff.mp (hn ▸ mul_pos hr hq')
  refine ⟨xne, ?_, ?_⟩
  · change (t (hopf (flipD z)))⁻¹ • w (hopf (flipD z)) = _
    rw [hopf_flip, t_flip, w_flip, finiteChart_proj]
    change (1 - t (finiteVal q))⁻¹ • conj (w (finiteVal q)) = _
    rw [finite_t, finite_w, conj_smul, smul_smul]; congr 1
    have hm : 1 - mass q = ‖q‖ ^ 2 * mass q := by
      unfold mass; field_simp [show 1 + ‖q‖ ^ 2 ≠ 0 by positivity]; ring
    rw [hm, mul_inv_rev]; field_simp [(mass_pos q).ne', hq'.ne']
  · change ‖z.val.fst‖⁻¹ • z.val.fst = _
    rw [hn, hx, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

private def embedI : O := WithLp.toLp 2 ((⟨0, 1, 0, 0⟩:Q), 0)
private def embedJ : O := WithLp.toLp 2 ((⟨0, 0, 1, 0⟩:Q), 0)
private def ell : O := WithLp.toLp 2 (0, 1)
private lemma j_norm : ‖embedJ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp; rw [sum_sq]; norm_num [embedJ, normSq_def']
private lemma ell_norm : ‖ell‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp; rw [sum_sq]; norm_num [ell]

/-- **Simultaneous right multiplication can change the octonionic Hopf image.**
There is a unit pair of octonions and a unit octonion $v$ such that replacing both
entries by their right products with $v$ moves the point to a different Hopf fiber.
Thus the quaternionic description by common right-unit orbits does not carry over to
this multiplication on the fifteen-sphere.

Source: This counterexample is derived here from the Cayley–Dickson formula and the
charts in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, pp. 378–379. -/
theorem exists_moving_fiber : ∃ (z : Domain) (v : UnitO), hopf (shiftPair z v) ≠ hopf z := by
  let j : UnitO := ⟨embedJ, mem_sphere_zero_iff_norm.mpr j_norm⟩
  let v : UnitO := ⟨ell, mem_sphere_zero_iff_norm.mpr ell_norm⟩
  refine ⟨(finiteChart (embedI, j)).val, v, ?_⟩
  rw [finiteChart_proj]; intro h
  have a := congrArg (fun z : O ↦ z.snd.imK) ((common_right_iff embedI j v).mp h)
  norm_num [times, embedI, embedJ, ell, j, v] at a

theorem sphereHSpace_apply (u v : UnitO) :
    (sphereHSpace.hmul (u, v)).val = times u.val v.val := by rfl

/-- **Dimensions of the octonionic Hopf spheres.** The real ambient dimensions of
the fiber, total and base spheres are eight, sixteen and nine. Thus the local product
charts have the dimensions $S^7\to S^{15}\to S^8$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.47, printed p. 378. -/
theorem dimensions : Module.finrank ℝ O = 8 ∧ Module.finrank ℝ (WithLp 2 (O × O)) = 16 ∧
    Module.finrank ℝ (WithLp 2 (O × ℝ)) = 9 := by
  have h : Module.finrank ℝ O = 8 := by
    rw [(WithLp.linearEquiv 2 ℝ (Q × Q)).finrank_eq, Module.finrank_prod,
      Quaternion.finrank_eq_four]
  refine ⟨h, ?_, ?_⟩ <;> rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, h]; simp

-- Conjugating the right inverse laws gives the corresponding left inverse laws.
private lemma left_cancel_unit (u : UnitO) (y : O) :
    times (conj u.val) (times u.val y) = y ∧ times u.val (times (conj u.val) y) = y := by
  have H := right_inverse_pair (conj y) u.val
  constructor
  · have h := congrArg conj H.1
    simpa only [star_times, star_star', unit_norm, one_pow, one_smul] using h
  · have h := congrArg conj H.2
    simpa only [star_times, star_star', unit_norm, one_pow, one_smul] using h

/-- **The orthogonal clutching maps of the octonionic Hopf bundle.** Left multiplication
by a unit octonion is an orthogonal transformation of the real eight-dimensional
coordinate space. Its inverse is left multiplication by the conjugate. Thus each
individual change of fiber phase in the Hopf overlap is an isometry; this does not
assert that octonion multiplication is associative.

Source: This orthogonal form of the chart change is derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.47, pp. 378–379. -/
def leftIsometry (u : UnitO) : O ≃ₗᵢ[ℝ] O where
  toFun := times u.val
  invFun := times (conj u.val)
  left_inv y := (left_cancel_unit u y).1
  right_inv y := (left_cancel_unit u y).2
  map_add' x y := by
    apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;>
      simp [times, mul_add, add_mul] <;> abel
  map_smul' r x := times_smul_right r u.val x
  norm_map' x := (norm_times u.val x).trans (by rw [unit_norm, one_mul])

theorem leftIsometry_apply (u : UnitO) (x : O) : leftIsometry u x = times u.val x := by rfl

theorem leftIsometry_symm_apply (u : UnitO) (x : O) :
    (leftIsometry u).symm x = times (conj u.val) x := by unfold leftIsometry; rfl

/-- **Equatorial clutching for the octonionic Hopf bundle.** On the equator, where
the finite slope $q$ has norm one, the two coordinate systems have transition
$(q,u)\mapsto(\bar q,L_q u)$, with $L_q$ the orthogonal transformation of left
multiplication by $q$. In general $qu$ and $uq$ differ.

Source: Derived here from the two charts of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.47, pp. 378–379. -/
theorem equator (q u : UnitO) : let z := (finiteChart (q.val, u)).val
    ∃ h : z.val.fst ≠ 0, (infinityChart.symm ⟨z, h⟩).1 = conj q.val ∧
      (infinityChart.symm ⟨z, h⟩).2.val = leftIsometry q u.val := by
  intro z
  obtain ⟨h, hb, hu⟩ := overlap q.val (ne_zero_of_mem_unit_sphere q) u
  exact ⟨h, by simpa only [unit_norm, one_pow, inv_one, one_smul] using hb,
    by simpa only [leftIsometry_apply, unit_norm, inv_one, one_smul] using hu⟩

end OctonionicHopf

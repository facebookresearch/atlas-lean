/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The quotient disk for relative homotopy

Collapsing the top and sides of a cube gives a closed disk. The full cubical boundary maps
onto its boundary sphere. The point representing the collapsed faces can be prescribed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher / AT / AT.pdf, PDF dated 26 October 2022), §4.1, p. 343.
  Page numbers here are those of that edition.
-/

public section

open Set Metric Topology
open scoped unitInterval Pointwise Topology.Homotopy

noncomputable section

namespace Cube
namespace RelativeDisk

variable {n : ℕ}
local notation "V" n => (Fin n → ℝ)
local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

-- Center the horizontal coordinates. The norm on the finite product is the maximum norm.
private def center (u : I^(Fin n)) : V n := fun i ↦ 2 * (u i : ℝ) - 1

private theorem center_le (u : I^(Fin n)) : ‖center u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i; rw [Real.norm_eq_abs, abs_le]; dsimp [center]
  constructor <;> linarith [(u i).2.1, (u i).2.2]

private theorem center_inj : Function.Injective (center (n := n)) := by
  intro u v h; funext i; apply Subtype.ext
  have hi := congrFun h i; dsimp [center] at hi; linarith

private theorem center_onto (w : V n) (hw : ‖w‖ ≤ 1) : ∃ u, center u = w := by
  have h (i) := abs_le.mp ((norm_le_pi_norm w i).trans hw : |w i| ≤ 1)
  refine ⟨fun i ↦ ⟨(w i + 1) / 2, by constructor <;> linarith [(h i).1, (h i).2]⟩, ?_⟩
  funext i; dsimp [center]; ring

private theorem center_eq_one (u : I^(Fin n)) : ‖center u‖ = 1 ↔ u ∈ boundary (Fin n) := by
  constructor
  · intro he; by_contra hb
    have hl : ‖center u‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (fun i ↦ by
      have h₀ : 0 < (u i : ℝ) := lt_of_le_of_ne (u i).2.1
        (fun e ↦ hb ⟨i, .inl (Subtype.ext e.symm)⟩)
      have h₁ : (u i : ℝ) < 1 := lt_of_le_of_ne (u i).2.2 (fun e ↦ hb ⟨i, .inr (Subtype.ext e)⟩)
      rw [Real.norm_eq_abs, abs_lt]; dsimp [center]; constructor <;> linarith)
    linarith
  · rintro ⟨i, h | h⟩ <;> apply le_antisymm (center_le u) <;>
      have hi := norm_le_pi_norm (center u) i <;> norm_num [center, h] at hi <;> exact hi

-- The slice at height z is a horizontal cube of radius z(1 - z).
private def body (n : ℕ) : Set ((V n) × ℝ) := {p | ‖p.1‖ ≤ p.2 * (1 - p.2)}

private theorem body_closed : IsClosed (body n) :=
  isClosed_le (continuous_norm.comp continuous_fst)
    (continuous_snd.mul (continuous_const.sub continuous_snd))

private theorem body_interior (p : (V n) × ℝ) :
    p ∈ interior (body n) ↔ ‖p.1‖ < p.2 * (1 - p.2) := by
  constructor
  · intro h; obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have h₁ : (p.1, p.2 + ε / 2) ∈ body n := hb (by
      rw [mem_ball, Prod.dist_eq]; simp [abs_of_pos hε]; linarith)
    have h₂ : (p.1, p.2 - ε / 2) ∈ body n := hb (by
      rw [mem_ball, Prod.dist_eq]; simp [abs_of_pos hε]; linarith)
    change ‖p.1‖ ≤ (p.2 + ε / 2) * (1 - (p.2 + ε / 2)) at h₁
    change ‖p.1‖ ≤ (p.2 - ε / 2) * (1 - (p.2 - ε / 2)) at h₂
    nlinarith [sq_pos_of_pos hε]
  · intro h
    exact interior_maximal (fun _ hz ↦ le_of_lt hz)
      (isOpen_lt (continuous_norm.comp continuous_fst)
        (continuous_snd.mul (continuous_const.sub continuous_snd))) h

private theorem body_convex : Convex ℝ (body n) := by
  intro p hp q hq a b ha hb hab
  change ‖a • p.1 + b • q.1‖ ≤ (a * p.2 + b * q.2) * (1 - (a * p.2 + b * q.2))
  calc
    _ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
      simpa [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb] using norm_add_le (a • p.1) (b • q.1)
    _ ≤ a * (p.2 * (1 - p.2)) + b * (q.2 * (1 - q.2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ ≤ _ := by
      have hb' : b = 1 - a := by linarith
      have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2 - q.2)); rw [hb'] at h ⊢; nlinarith

-- Scale the centered cube by a height which vanishes exactly on the sides and the top.
private def height (p : (I^(Fin n)) × I) : ℝ := (1 - (p.2 : ℝ)) * (1 - ‖center p.1‖)
private theorem height_nn (p : (I^(Fin n)) × I) : 0 ≤ height p :=
  mul_nonneg (sub_nonneg.mpr p.2.2.2) (sub_nonneg.mpr (center_le _))
private theorem height_le (p : (I^(Fin n)) × I) : height p ≤ 1 - ‖center p.1‖ := by
  unfold height; exact mul_le_of_le_one_left (sub_nonneg.mpr (center_le _)) (by linarith [p.2.2.1])
private theorem height_zero (p : (I^(Fin n)) × I) :
    height p = 0 ↔ p.1 ∈ boundary _ ∨ p.2 = 1 := by
  simp only [height, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), center_eq_one]
  change (p.2.val = (1 : I).val ∨ _) ↔ _; rw [Subtype.val_inj]; tauto

private def project (p : (I^(Fin n)) × I) : body n :=
  ⟨(height p • center p.1, height p), by
    change ‖height p • center p.1‖ ≤ height p * (1 - height p)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (height_nn _)]
    exact mul_le_mul_of_nonneg_left (by linarith [height_le p]) (height_nn _)⟩

private theorem project_cont : Continuous (project (n := n)) := by
  have hc : Continuous (center (n := n)) := continuous_pi fun i ↦
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  have hh : Continuous (height (n := n)) := (continuous_const.sub
    (continuous_subtype_val.comp continuous_snd)).mul
    (continuous_const.sub (hc.comp continuous_fst).norm)
  exact ((hh.smul (hc.comp continuous_fst)).prodMk hh).subtype_mk _

-- Away from height zero recover the centered coordinate by division, then recover time.
private theorem project_onto : Function.Surjective (project (n := n)) := by
  rintro ⟨⟨w, z⟩, hp⟩; change ‖w‖ ≤ z * (1 - z) at hp
  have hz : 0 ≤ z := by nlinarith [norm_nonneg w, sq_nonneg z]
  by_cases h0 : z = 0
  · subst z; have hw : w = 0 := norm_le_zero_iff.mp (by simpa using hp)
    subst w; refine ⟨(0, 1), Subtype.ext ?_⟩; simp [project, height]
  · have hz' := lt_of_le_of_ne hz (Ne.symm h0)
    let v := z⁻¹ • w
    have hv : ‖v‖ ≤ 1 - z := by
      rw [show ‖v‖ = ‖w‖ / z by simp [v, norm_smul, abs_of_pos hz', div_eq_inv_mul]]
      exact (div_le_iff₀ hz').mpr (by linarith)
    obtain ⟨u, hu⟩ := center_onto v (by linarith)
    let t : I := ⟨1 - z / (1 - ‖v‖), by
      have : 0 < 1 - ‖v‖ := by linarith
      constructor
      · exact sub_nonneg.mpr ((div_le_one this).mpr (by linarith))
      · exact sub_le_self _ (div_nonneg hz this.le)⟩
    have ht : height (u, t) = z := by
      dsimp [height, t]; rw [hu]; field_simp [show 1 - ‖v‖ ≠ 0 by linarith]; ring
    refine ⟨(u, t), Subtype.ext (Prod.ext ?_ ht)⟩; change height (u, t) • center u = w
    rw [ht, hu]; simp [v, smul_smul, h0]

private theorem project_eq_zero (p : (I^(Fin n)) × I) :
    (project p).val = 0 ↔ p.1 ∈ boundary _ ∨ p.2 = 1 := by
  rw [← height_zero]; exact ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ by simp [project, h]⟩

private theorem project_fibers (p q : (I^(Fin n)) × I) : project p = project q ↔ p = q ∨
    (p.1 ∈ boundary _ ∨ p.2 = 1) ∧ (q.1 ∈ boundary _ ∨ q.2 = 1) := by
  constructor
  · intro h; have hz : height p = height q := congrArg (fun z : body n ↦ z.val.2) h
    by_cases h0 : height p = 0
    · exact .inr ⟨(height_zero p).mp h0, (height_zero q).mp (hz ▸ h0)⟩
    · have hw : height p • center p.1 = height q • center q.1 :=
        congrArg (fun z : body n ↦ z.val.1) h
      rw [← hz] at hw
      have hu := center_inj (smul_right_injective _ h0 hw)
      refine .inl (Prod.ext hu (Subtype.ext ?_)); have h' := hz; unfold height at h'; rw [hu] at h'
      have hn : 1 - ‖center q.1‖ ≠ 0 := fun he ↦ h0 (by simp [height, hu, he])
      exact sub_right_injective ((mul_left_inj' hn).mp h')
  · rintro (rfl | ⟨hp, hq⟩); · rfl
    exact Subtype.ext (((project_eq_zero p).mpr hp).trans ((project_eq_zero q).mpr hq).symm)

private theorem project_frontier (p : (I^(Fin n)) × I) : (project p).val ∈ frontier (body n) ↔
    p.1 ∈ boundary _ ∨ p.2 = 1 ∨ p.2 = 0 := by
  rw [frontier, body_closed.closure_eq]; change _ ∧ _ ↔ _
  rw [body_interior]; simp only [not_lt]; have h := (project p).2
  change ‖height p • center p.1‖ ≤ height p * (1 - height p) at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (height_nn _)] at h
  change (_ ∧ height p * (1 - height p) ≤ ‖height p • center p.1‖) ↔ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (height_nn _)]
  have h0 := height_zero p
  have ht : 1 - height p = ‖center p.1‖ ↔ p.2 = 0 ∨ p.1 ∈ boundary _ := by
    rw [← center_eq_one, ← Subtype.val_inj (a := p.2) (b := (0 : I))]; change _ ↔ p.2.val = 0 ∨ _
    have he : 1 - height p - ‖center p.1‖ = (p.2 : ℝ) * (1 - ‖center p.1‖) := by unfold height; ring
    rw [← sub_eq_zero, he, mul_eq_zero, sub_eq_zero]; tauto
  by_cases ha : height p = 0
  · have hc := h0.mp ha; simp [ha, (project p).2]; tauto
  · have hp := lt_of_le_of_ne (height_nn p) (Ne.symm ha)
    rw [mul_le_mul_iff_right₀ hp]; have hl := height_le p
    constructor
    · intro h; rcases ht.mp (by linarith [h.2]) with hh | hh <;> tauto
    · intro h; refine ⟨(project p).2, (ht.mpr (by tauto)).le⟩

-- Round the convex image using its full - dimensional interior; this preserves the frontier,
-- not just the homeomorphism type of its carrier.
private theorem roundBody (n : ℕ) : ∃ e : ((V n) × ℝ) ≃ₜ E n,
    e '' body n = closedBall 0 1 ∧ e '' frontier (body n) = sphere 0 1 := by
  let L : ((V n) × ℝ) ≃L[ℝ] E n := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let K := L '' body n
  have hkc : Convex ℝ K := body_convex.linear_image L.toLinearMap
  have hcomp : IsCompact (body n) := by
    have he : Set.range (fun p : (I^(Fin n)) × I ↦ (project p).val) = body n := by
      ext a; constructor
      · rintro ⟨p, rfl⟩; exact (project p).2
      · intro ha; obtain ⟨p, hp⟩ := project_onto (⟨a, ha⟩ : body n)
        exact ⟨p, congrArg Subtype.val hp⟩
    rw [← he]; exact isCompact_range (continuous_subtype_val.comp project_cont)
  have hki : (interior K).Nonempty := by
    change (interior (L.toHomeomorph '' body n)).Nonempty
    rw [← L.toHomeomorph.image_interior]
    exact (show (interior (body n)).Nonempty from
      ⟨(0, 1 / 2), (body_interior _).mpr (by norm_num)⟩).image _
  obtain ⟨e, _, hball, hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hkc hki ((hcomp.image L.continuous).isBounded)
  have hcl : IsClosed K := (hcomp.image L.continuous).isClosed
  rw [hcl.closure_eq] at hball
  refine ⟨L.toHomeomorph.trans e, ?_, ?_⟩
  · change (e ∘ L) '' body n = _; rw [Set.image_comp]; exact hball
  · change (e ∘ L.toHomeomorph) '' frontier (body n) = _
    rw [Set.image_comp, L.toHomeomorph.image_frontier]; exact hs

end RelativeDisk

open RelativeDisk

/-- **Relative cube as a marked disk.** For every $m\ge0$ and every marked point $s$ on the
boundary of the closed Euclidean $(m+1)$-disk, there is a quotient map from $I^m\times I$ to
the disk. It collapses the top and all vertical sides to $s$ and makes no other identifications.
The inverse image of the boundary sphere is precisely the boundary of the cube. When $m=0$,
there are no vertical sides and the two ends of the interval map to distinct boundary points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343, for the cube - to - disk identification of triples. -/
theorem exists_relativeDiskQuotient (n : ℕ)
    (s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ q : C((I^(Fin n)) × I, closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      IsQuotientMap q ∧
      (∀ p, (q p).val = s.val ↔ p.1 ∈ boundary _ ∨ p.2 = 1) ∧
      (∀ p r, q p = q r ↔ p = r ∨
        (p.1 ∈ boundary _ ∨ p.2 = 1) ∧ (r.1 ∈ boundary _ ∨ r.2 = 1)) ∧
      (∀ p, (q p).val ∈ sphere 0 1 ↔ p.1 ∈ boundary _ ∨ p.2 = 1 ∨ p.2 = 0) := by
  obtain ⟨e, hD, hS⟩ := roundBody n
  have hfront : (0 : (Fin n → ℝ) × ℝ) ∈ frontier (body n) := by
    have h := (project_frontier ((0 : I^(Fin n)), 1)).mpr (.inr (.inl rfl))
    change ((0 : Fin n → ℝ), (0 : ℝ)) ∈ frontier (body n)
    simpa [project, height] using h
  have he0 := mem_sphere_zero_iff_norm.mp (hS ▸ Set.mem_image_of_mem e hfront)
  let R := (ℝ ∙ (e 0 - s.val))ᗮ.reflection
  have hR : R (e 0) = s.val := Submodule.reflection_sub (he0.trans (norm_eq_of_mem_sphere s).symm)
  let q : C((I^(Fin n)) × I, closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨fun p ↦ ⟨R (e (project p).val), mem_closedBall_zero_iff.mpr (by
      rw [R.norm_map]
      exact mem_closedBall_zero_iff.mp (hD ▸ Set.mem_image_of_mem e (project p).2))⟩,
      (R.continuous.comp (e.continuous.comp
        (continuous_subtype_val.comp project_cont))).subtype_mk _⟩
  have onto : Function.Surjective q := by
    intro y
    have hy : R.symm y.val ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr
      ((R.symm.norm_map _).le.trans (mem_closedBall_zero_iff.mp y.2))
    have himg : R.symm y.val ∈ e '' body n := Set.mem_of_mem_of_subset hy hD.ge
    obtain ⟨w, hw, he⟩ := himg
    obtain ⟨p, hp⟩ := project_onto (⟨w, hw⟩ : body n)
    refine ⟨p, Subtype.ext ?_⟩; change R (e (project p).val) = y.val
    rw [hp]; exact (congrArg R he).trans (R.apply_symm_apply _)
  refine ⟨q, .of_surjective_continuous onto q.continuous, fun p ↦ ?_, fun p r ↦ ?_, fun p ↦ ?_⟩
  · change R (e (project p).val) = s.val ↔ _
    rw [← hR, R.injective.eq_iff, e.injective.eq_iff, project_eq_zero]
  · rw [Subtype.ext_iff]; change R (e (project p).val) = R (e (project r).val) ↔ _
    rw [R.injective.eq_iff, e.injective.eq_iff, Subtype.val_inj, project_fibers]
  · rw [mem_sphere_zero_iff_norm]; change ‖R (e (project p).val)‖ = 1 ↔ _
    rw [R.norm_map, ← mem_sphere_zero_iff_norm, ← hS, e.injective.mem_set_image, project_frontier]

/-- **Homeomorphism from the relative cube quotient to the disk.** Identify every pair of
points in the union of the top and the vertical sides of $I^m\times I$, with no other
identifications. For any chosen boundary point $s$ of $D^{m+1}$ there is a homeomorphism
from this quotient to the disk taking the collapsed class to $s$ and taking precisely the
classes represented by boundary points of the cube to the boundary sphere.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343. -/
theorem exists_relativeDiskHomeomorph (n : ℕ)
    (s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let J := {p : (I^(Fin n)) × I | p.1 ∈ boundary _ ∨ p.2 = 1}
    let R := fun p r ↦ p ∈ J ∧ r ∈ J
    ∃ e : Quot R ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (∀ p, (e (Quot.mk R p)).val = s.val ↔ p ∈ J) ∧
      (∀ p, (e (Quot.mk R p)).val ∈ sphere 0 1 ↔ p ∈ J ∨ p.2 = 0) := by
  intro J R
  obtain ⟨q, hq, hs, hk, hb⟩ := exists_relativeDiskQuotient n s
  let g := Quot.lift (r := R) q (fun p r h ↦ (hk p r).mpr (.inr h))
  have hg : Function.Bijective g := by
    constructor
    · intro a b; induction a using Quot.inductionOn with | h p => ?_
      induction b using Quot.inductionOn with | h r => ?_
      intro h
      rcases (hk p r).mp h with rfl | hJ
      · rfl
      · exact Quot.sound hJ
    · intro z; obtain ⟨p, rfl⟩ := hq.surjective z; exact ⟨Quot.mk R p, rfl⟩
  have hc : Continuous g := continuous_quot_lift _ q.continuous
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) hc, hs,
    fun p ↦ (hb p).trans or_assoc.symm⟩

end Cube

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.BasedSphereMaps
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Extending a based sphere map over the disk

A based sphere map represents the constant class precisely when its boundary values can be
extended over the closed disk. No connectedness of the target space is needed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, pp. 340–341
  (sphere representatives), p. 346, and proof of Lemma 4.7, p. 348 (extension over a cell).
  Page numbers here are those of that edition.
-/

@[expose] public section

open Metric Set Topology ContinuousMap
open scoped unitInterval

namespace ContinuousMap.BasedHomotopyClass

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

local notation "E" => EuclideanSpace ℝ (Fin ((n + 1) + 1))
local notation "S" => Subtype (Membership.mem (sphere (0 : E) 1))
local notation "D" => Subtype (Membership.mem (closedBall (0 : E) 1))

private noncomputable def radial : C(I × S, D) where
  toFun p := ⟨(p.1 : ℝ) • p.2.val, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1,
      mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
    exact p.1.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)

private theorem radial_norm (p : I × S) : ‖(radial p).val‖ = p.1.val := by
  simp [radial, norm_smul, abs_of_nonneg p.1.2.1, mem_sphere_zero_iff_norm.mp p.2.property]

private theorem radial_onto (s : S) : Function.Surjective (radial (n := n)) := by
  intro z
  by_cases hz : z.val = 0
  · exact ⟨(0, s), Subtype.ext (by simp [radial, hz])⟩
  · have hp : 0 < ‖z.val‖ := norm_pos_iff.mpr hz
    let t : I := ⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
    let u : S := ⟨‖z.val‖⁻¹ • z.val, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])⟩
    exact ⟨(t, u), Subtype.ext (by simp [radial, t, u, smul_smul, hp.ne'])⟩

private theorem radial_fibers {p q : I × S} (h : radial p = radial q) :
    p = q ∨ (p.1 = 0 ∧ q.1 = 0) := by
  obtain ⟨t, u⟩ := p; obtain ⟨v, w⟩ := q
  have ht : t = v := Subtype.ext ((radial_norm (t, u)).symm.trans
    ((congrArg (fun y : D ↦ ‖y.val‖) h).trans (radial_norm (v, w))))
  subst v
  by_cases h₀ : t = 0
  · exact Or.inr ⟨h₀, h₀⟩
  · left; apply congrArg (Prod.mk t); apply Subtype.ext
    have ht' : (t : ℝ) ≠ 0 := fun e ↦ h₀ (Subtype.ext e)
    have h' := congrArg (fun y : D ↦ (t : ℝ)⁻¹ • y.val) h
    simpa [radial, smul_smul, ht'] using h'

/-- **A based sphere class is constant exactly when it extends over the disk.** Let $k\ge1$,
let $s\in S^k$, and let $f:S^k\to X$ be continuous with $f(s)=x$. Its homotopy class relative
to $s$ equals the class of the constant map at $x$ if and only if there is a continuous
$F:D^{k+1}\to X$ whose restriction to $S^k$ is $f$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340–341 (based sphere classes), p. 346 and proof of Lemma 4.7,
p. 348 (the disk-extension criterion). -/
theorem sphere_mk_eq_const_iff_extends (s : S) (x : X) (f : C(S, X)) (hf : f s = x) :
    mk f hf = mk (const S x) (show const S x s = x from rfl) ↔
      ∃ F : C(D, X), ∀ z : S, F ⟨z.val, sphere_subset_closedBall z.property⟩ = f z := by
  constructor
  · intro he
    obtain ⟨H⟩ := Quotient.exact he
    let h := H.toHomotopy.symm.toContinuousMap
    have hh : Function.FactorsThrough h radial := by
      intro a b hab
      rcases radial_fibers hab with rfl | ⟨ha, hb⟩
      · rfl
      · change H (unitInterval.symm a.1, a.2) = H (unitInterval.symm b.1, b.2)
        rw [ha, hb, unitInterval.symm_zero, H.apply_one, H.apply_one]; rfl
    have hq : IsQuotientMap radial := .of_surjective_continuous (radial_onto s) radial.continuous
    let F := hq.lift h hh
    refine ⟨F, fun z ↦ ?_⟩
    have h1 : radial (1, z) = ⟨z.val, sphere_subset_closedBall z.property⟩ := by
      apply Subtype.ext; simp [radial]
    rw [← h1]
    exact (congrArg (fun g : C(I × S, X) ↦ g (1, z)) (hq.lift_comp h hh)).trans
      (H.toHomotopy.symm.apply_one z)
  · rintro ⟨F, hF⟩
    let seg (p : I × S) : D := ⟨AffineMap.lineMap p.2.val s.val (p.1 : ℝ),
      (convex_closedBall (0 : E) 1).lineMap_mem (sphere_subset_closedBall p.2.2)
        (sphere_subset_closedBall s.2) p.1.2⟩
    have hc : Continuous seg := Continuous.subtype_mk (by
      simp only [AffineMap.lineMap_apply_module]; fun_prop) _
    have seg₀ (z : S) : seg (0, z) = ⟨z.val, sphere_subset_closedBall z.2⟩ := by
      apply Subtype.ext; simp [seg]
    have seg₁ (z : S) : seg (1, z) = ⟨s.val, sphere_subset_closedBall s.2⟩ := by
      apply Subtype.ext; simp [seg]
    have seg_s (t : I) : seg (t, s) = ⟨s.val, sphere_subset_closedBall s.2⟩ := by
      apply Subtype.ext; simp [seg]
    apply Quotient.sound
    refine ⟨{ toFun := fun p ↦ F (seg p), continuous_toFun := F.continuous.comp hc,
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro z; exact (congrArg F (seg₀ z)).trans (hF z)
    · intro z; exact (congrArg F (seg₁ z)).trans ((hF s).trans hf)
    · intro t z hz; obtain rfl : z = s := hz
      exact (congrArg F (seg_s t)).trans (hF _)

/-- **Triviality in the homotopy group is disk extendability.** Let $f:(S^k, s)\to(X,x)$ be
based and continuous with $k\ge1$. In the sphere presentation of $\pi_k(X,x)$, the class
$[f]$ is the identity if and only if $f$ extends continuously to $D^{k+1}$. The presentation is
given by a continuous surjection $q:I^k\to S^k$ that sends the boundary to $s$ and identifies
no distinct points unless both are on the boundary; it represents $[f]$ by $f\circ q$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340–341, 346 and proof of Lemma 4.7, p. 348. -/
theorem precompCube_sphere_eq_one_iff_extends (s : S) (x : X) (f : C(S, X)) (hf : f s = x)
    (q : C(I^Fin (n + 1), S)) (hq : Function.Surjective q)
    (hb : ∀ u ∈ Cube.boundary _, q u = s)
    (hk : ∀ u v, q u = q v → u = v ∨ u ∈ Cube.boundary _ ∧ v ∈ Cube.boundary _) :
    precompCube x q hb (mk f hf) = 1 ↔
      ∃ F : C(D, X), ∀ z : S, F ⟨z.val, sphere_subset_closedBall z.property⟩ = f z := by
  have hconst : precompCube x q hb (mk (const S x) (show const S x s = x from rfl)) = 1 := by
    rw [HomotopyGroup.one_def]; rfl
  rw [← hconst, (precompCube_bijective_sphere n x q hq hb hk).injective.eq_iff]
  exact sphere_mk_eq_const_iff_extends s x f hf

end ContinuousMap.BasedHomotopyClass

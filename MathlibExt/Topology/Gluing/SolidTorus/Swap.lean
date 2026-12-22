/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Gluing.SolidTorus.Bidisk
public import MathlibExt.Topology.Sphere.ContinuousLinearEquiv
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-!
# The swap double of a solid torus
-/

public noncomputable section
open Set Metric Topology Function
namespace Topology.SolidTorusGluing
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => Circle × D
local notation "T" => Circle × Circle
local notation "L" => WithLp 2 (ℂ × ℂ)
local notation "S" => sphere (0 : L) 1
local notation "swap" => Homeomorph.prodComm Circle Circle

/-- **Gluing two solid tori by the boundary factor swap gives a three-sphere.**
Identify the left boundary point $(u,v)$ of $S^1\times D^2$ with the right boundary point $(v,u)$
of a second copy. The quotient is homeomorphic to the round unit sphere in
$\mathbb C\oplus_2\mathbb C$. On the left it sends $(u,b)$ to the Euclidean normalization of
$(u,b)$, and on the right to the Euclidean normalization of $(b,u)$.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.25, printed p. 123. The marked coordinate formula is derived here. -/
def swapDouble : Space swap ≃ₜ S :=
  bidisk.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.unitSphereHomeomorph

lemma round_read (q : Space swap) : (swapDouble q).val =
    ‖WithLp.toLp 2 (bidisk q).val‖⁻¹ • WithLp.toLp 2 (bidisk q).val := by rfl

/-- **The inverse swap chart divides both spherical coordinates by their maximum modulus.**
Given $(z,w)$ on the round three-sphere, the corresponding bidisk boundary coordinates are
$(z,w)/\max(|z|,|w|)$. This formula applies on both cores and on the common torus.

Source: Derived here for the swap gluing posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.25, printed p. 123. -/
theorem inverse_read (z : S) : (bidisk (swapDouble.symm z)).val =
    (max ‖z.val.fst‖ ‖z.val.snd‖)⁻¹ • (z.val.fst, z.val.snd) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.unitSphereHomeomorph
  change (bidisk (bidisk.symm (e.symm z))).val = _
  rw [bidisk.apply_symm_apply]; rfl

lemma swap_left (p : V) : (swapDouble (left swap p)).val =
    ‖WithLp.toLp 2 ((p.1 : ℂ), p.2.val)‖⁻¹ • WithLp.toLp 2 ((p.1 : ℂ), p.2.val) := by
  simp [swapDouble, bidisk_left, face]
lemma swap_right (p : V) : (swapDouble (right swap p)).val =
    ‖WithLp.toLp 2 (p.2.val, (p.1 : ℂ))‖⁻¹ • WithLp.toLp 2 (p.2.val, (p.1 : ℂ)) := by
  simp [swapDouble, bidisk_right, otherFace]

private lemma seam_norm (p : T) : ‖WithLp.toLp 2 ((p.1 : ℂ), (p.2 : ℂ))‖ = Real.sqrt 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change ‖(p.1 : ℂ)‖^2 + ‖(p.2 : ℂ)‖^2 = 2; simp; norm_num

lemma swap_seam (p : T) : (swapDouble (left swap (rim p))).val =
    (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ((p.1 : ℂ), (p.2 : ℂ)) := by
  rw [swap_left]; simp [rim, seam_norm]

lemma swap_cores (u : Circle) :
    (swapDouble (left swap (u, ⟨0, mem_closedBall_self zero_le_one⟩))).val =
      WithLp.toLp 2 ((u : ℂ), 0) ∧
    (swapDouble (right swap (u, ⟨0, mem_closedBall_self zero_le_one⟩))).val =
      WithLp.toLp 2 (0, (u : ℂ)) := by
  rw [swap_left, swap_right]; simp

end Topology.SolidTorusGluing

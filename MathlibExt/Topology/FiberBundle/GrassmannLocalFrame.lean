/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.FiberBundle.GrassmannProjectorTopology
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic

/-! # Local frames obtained from orthogonal projections

The private continuity argument adapts `Topology/Homotopy/FrameNormalization.lean` on the
stable-real-stiefel-contraction branch. The graph topology is the one on `RealGrassmannian`.
-/
noncomputable section
open Set Function Module Topology RealGrassmannian Submodule InnerProductSpace

namespace GrassmannFrame
variable {k n : ℕ}
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "V" k:arg n:arg => {v : Fin k → E n // Orthonormal ℝ v}

private lemma normalize_cont {A : Type*} [TopologicalSpace A] (v : A → Fin k → E n)
    (hv : Continuous v) (ind : ∀ a, LinearIndependent ℝ (v a)) :
    Continuous (fun a ↦ gramSchmidtNormed ℝ (v a)) := by
  have formula (w : Fin k → E n) (i : Fin k) : gramSchmidt ℝ w i = w i - ∑ j ∈ Finset.Iio i,
      (inner ℝ (gramSchmidt ℝ w j) (w i) / ‖gramSchmidt ℝ w j‖ ^ 2) • gramSchmidt ℝ w j := by
    exact eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℝ w i).symm
  have c (i : Fin k) : Continuous (fun a ↦ gramSchmidt ℝ (v a) i) := by
    apply wellFounded_lt.induction i; intro i ih
    simp_rw [formula (v _) i]; apply ((continuous_apply i).comp hv).sub
    apply continuous_finsetSum; intro j hj
    have cj := ih j (Finset.mem_Iio.mp hj)
    exact ((cj.inner ((continuous_apply i).comp hv)).div (cj.norm.pow 2)
      (fun a ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (ind a))))).smul cj
  apply continuous_pi; intro i
  exact ((c i).norm.inv₀ (fun a ↦ norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (ind a)))).smul (c i)

public def patch (u : V k n) : Set (RealGrassmannian k n) :=
  {P | LinearIndependent ℝ (fun i ↦ projector P (u.val i))}

public theorem mem_patch_iff (u : V k n) (P : RealGrassmannian k n) :
    P ∈ patch u ↔ LinearIndependent ℝ (fun i ↦ projector P (u.val i)) := by rfl

private lemma projected_cont (u : V k n) : Continuous (fun P : RealGrassmannian k n ↦
    fun i ↦ projector P (u.val i)) :=
  continuous_pi (fun _ ↦ projector_embedding.continuous.clm_apply continuous_const)

public theorem patch_open (u : V k n) : IsOpen (patch u) :=
  isOpen_setOfPred_linearIndependent.preimage (projected_cont u)

private lemma at_reference (u : V k n) : (fun i ↦ projector (plane u) (u.val i)) = u.val := by
  funext i; rw [projector_eq]; apply Submodule.starProjection_eq_self_iff.mpr; rw [carrier_plane]
  exact subset_span (mem_range_self i)

public theorem patch_base (u : V k n) : plane u ∈ patch u := by
  change LinearIndependent ℝ _; rw [at_reference]; exact u.property.linearIndependent

/-- **A unit operator-norm neighborhood lies inside a frame chart.**
If a plane’s orthogonal projector differs from the reference plane’s projector by less
than one in operator norm, projecting the reference frame gives linearly independent
columns, so the plane lies in the local frame patch.

Source: Derived here for the real frame bundle in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem near_mem_patch (u : V k n) (P : RealGrassmannian k n)
    (small : ‖projector (plane u) - projector P‖ < 1) : P ∈ patch u := by
  let S := carrier (plane u)
  let b (i : Fin k) : S :=
    ⟨u.val i, by
      change u.val i ∈ carrier (plane u); rw [carrier_plane]; exact subset_span (mem_range_self i)⟩
  have independent := (S.subtypeₗᵢ.orthonormal_comp_iff (v := b) |>.mp u.property).linearIndependent
  let L := (projector P).comp S.subtypeL
  have inj : Injective L := by
    rw [injective_iff_map_eq_zero]; intro x zero
    have fix : projector (plane u) x.val = x.val := by
      rw [projector_eq]; exact Submodule.starProjection_eq_self_iff.mpr x.property
    have hzero : projector P x.val = 0 := zero
    by_contra hx; have nz : 0 < ‖x.val‖ := norm_pos_iff.mpr (fun h ↦ hx (Subtype.ext h))
    have bound := (projector (plane u) - projector P).le_opNorm x.val
    rw [sub_apply, fix, hzero, sub_zero] at bound
    exact (not_lt_of_ge bound) (by simpa using mul_lt_mul_of_pos_right small nz)
  exact independent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr inj)

/-- **A continuous frame family on the projected-column patch.**
Fix an ordered orthonormal $k$-frame $u = (u_1, \dots, u_k)$ in Euclidean $\mathbb R^n$. Its
patch is the set of $k$-planes $P$ such that the orthogonal projections
$\pi_P u_1, \dots, \pi_P u_k$ of $u_1, \dots, u_k$ onto $P$ are linearly independent. To each
$P$ in the patch, this assigns the ordered orthonormal frame obtained from
$\pi_P u_1, \dots, \pi_P u_k$, in this order, by normalized Gram–Schmidt. The assignment is
continuous in $P$.

Source: Follows A. Hatcher, *Algebraic Topology*, author's online edition, §4.2,
Example 4.53, pp. 381–382, for the finite real frame-to-plane bundle
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def localFrame (u : V k n) : C(patch u, V k n) := ⟨fun P ↦
  ⟨gramSchmidtNormed ℝ (fun i ↦ projector P.val
    (u.val i)), gramSchmidtNormed_orthonormal P.property⟩,
  (normalize_cont _ ((projected_cont u).comp continuous_subtype_val)
    (fun P ↦ P.property)).subtype_mk _⟩

public theorem localFrame_apply (u : V k n) (P : patch u) : (localFrame u P).val =
    gramSchmidtNormed ℝ (fun i ↦ projector P.val (u.val i)) := by rfl

public theorem localFrame_plane (u : V k n) (P : patch u) : plane (localFrame u P) = P.val := by
  apply carrier_injective
  apply Submodule.eq_of_le_of_finrank_eq _ ((carrier_rank _).trans (carrier_rank _).symm)
  rw [carrier_plane, localFrame_apply, span_gramSchmidtNormed_range, span_gramSchmidt]
  apply span_le.mpr; rintro _ ⟨i, rfl⟩
  simp [projector_eq]

public theorem localFrame_at_base (u : V k n) : localFrame u ⟨plane u, patch_base u⟩ = u := by
  apply Subtype.ext; rw [localFrame_apply, at_reference]; funext i
  simp [gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ u.2.2, u.2.1 i]

end GrassmannFrame
end

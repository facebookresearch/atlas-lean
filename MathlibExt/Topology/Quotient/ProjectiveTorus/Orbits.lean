/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ProjectiveTorus.Assembly
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic

/-!
# The coordinatewise circle action and its orbit quotient
-/

public noncomputable section
open Set Function Convexity Projectivization
open scoped LinearAlgebra.Projectivization
namespace Topology.ProjectiveTorus

variable {ι : Type*}

scoped instance coordComm : SMulCommClass (ι → Circle) ℂ (ι → ℂ) :=
  SMulCommClass.symm _ _ _

lemma continuous_action : Continuous (fun u : (ι → Circle) × ℙ ℂ (ι → ℂ) => u.1 • u.2) := by
  have quotient := isOpenQuotientMap_mk' (K := ℂ) (V := ι → ℂ)
  rw [← (IsOpenQuotientMap.id.prodMap quotient).continuous_comp_iff]
  apply Projectivization.continuous_mk _; apply continuous_pi; intro i
  change Continuous fun u : (ι → Circle) × {v : ι → ℂ // v ≠ 0} => (u.1 i : ℂ) * u.2.val i
  exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

lemma continuous_rotate (g : ι → Circle) : Continuous (fun p : ℙ ℂ (ι → ℂ) => g • p) :=
  continuous_action.comp (continuous_const.prodMk continuous_id)

variable [Fintype ι]

lemma weights_rotate (p : ℙ ℂ (ι → ℂ)) (g : ι → Circle) : weights (g • p) = weights p := by
  induction p using Projectivization.ind with | h v hv =>
    apply StdSimplex.ext; ext i; simp only [smul_mk,weights_mk,act_mass,act_coord,norm_mul,
      Circle.norm_coe,one_mul]

lemma rotate_assemble (t : StdSimplex ℝ ι) (g h : ι → Circle) :
    g • assemble t h = assemble t (g*h) := by
  unfold assemble; rw [smul_mk]; simp only [mul_smul]

lemma representation (p : ℙ ℂ (ι → ℂ)) : ∃ g : ι → Circle, assemble (weights p) g = p := by
  induction p using Projectivization.ind with | h v hv => exact ⟨_,rebuild v hv⟩

/-- **Two complex projective points have the same weights precisely on one coordinate torus orbit.**
The torus acts by independent unit complex multipliers on homogeneous coordinates. Two points
of finite complex projective space have the same normalized squared coordinate norms exactly
when one is a coordinatewise torus translate of the other, including when some coordinates vanish.

Source: Classifying these orbits is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§29, Problem 29.8x, printed p. 158. -/
theorem orbit_test (p q : ℙ ℂ (ι → ℂ)) : weights p = weights q ↔
    p ∈ MulAction.orbit (ι → Circle) q := by
  constructor
  · intro e; obtain ⟨g,hg⟩ := representation p; obtain ⟨h,hh⟩ := representation q
    use g*h⁻¹; change (g*h⁻¹) • q = p
    rw [← hh, rotate_assemble, inv_mul_cancel_right, ← e]; exact hg
  · rintro ⟨g,rfl⟩; exact weights_rotate q g

lemma weights_quotient : IsOpenQuotientMap (weights (ι := ι)) := by
  have sec := section_read (ι := ι)
  have hq : IsQuotientMap (weights (ι := ι)) := by
    apply IsQuotientMap.of_inverse sec.1 continuous_weights; intro t; exact sec.2 t 1
  refine ⟨hq.surjective,hq.continuous,?_⟩; intro U hu; rw [← hq.isOpen_preimage]
  have e : weights ⁻¹' (weights '' U) = ⋃ g : ι → Circle, (fun p => g • p) ⁻¹' U := by
    ext p; simp only [mem_preimage,mem_image,mem_iUnion]; constructor
    · rintro ⟨q,hq',eq⟩; obtain ⟨g,rfl⟩ := (orbit_test q p).mp eq; exact ⟨g,hq'⟩
    · rintro ⟨g,hg⟩; exact ⟨g • p,hg,weights_rotate p g⟩
  rw [e]; exact isOpen_iUnion fun g => hu.preimage (continuous_rotate g)

/-- **The orbit space of the coordinate torus on complex projective space is the closed simplex.**
Quotienting finite complex projective space by independent coordinate phases gives the real
standard simplex on the coordinate set. The marked homeomorphism sends each orbit to its
normalized squared coordinate norms, and the projection is an open quotient map.

Source: Identifying this orbit space is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§29, Problem 29.8x, printed p. 158. -/
def simplex_quotient : Quotient (MulAction.orbitRel (ι → Circle) (ℙ ℂ (ι → ℂ))) ≃ₜ StdSimplex ℝ ι :=
  let f : C(ℙ ℂ (ι → ℂ), StdSimplex ℝ ι) := ⟨weights,continuous_weights⟩
  (Homeomorph.Quotient.congrRight (r' := Setoid.ker f) fun p q => (orbit_test p q).symm).trans
    (IsQuotientMap.homeomorph (f := f) weights_quotient.isQuotientMap)

lemma quotient_read (p : ℙ ℂ (ι → ℂ)) : simplex_quotient (Quotient.mk _ p) = weights p := by rfl

end Topology.ProjectiveTorus

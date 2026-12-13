/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Normed.Module.Ball.Action
import MathlibExt.Geometry.Manifold.HairyBall
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic

/-! # Coincidence of a line assignment with the radial line -/
noncomputable section
open Metric Set Function Projectivization NormedSpace Topology Module
open scoped LinearAlgebra.Projectivization RealInnerProductSpace Topology
namespace ProjectiveCoincidence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => sphere (0 : E) 1

private def direction : C(S, ℙ ℝ E) :=
  ⟨fun v ↦ mk ℝ v.val (ne_zero_of_mem_unit_sphere v), continuous_mk continuous_subtype_val _⟩
private lemma sign_cases (r : sphere (0 : ℝ) 1) : r = 1 ∨ r = -1 :=
  ((abs_eq zero_le_one).mp (mem_sphere_zero_iff_norm.mp r.2)).imp Subtype.ext Subtype.ext
private lemma direction_orbit (x y : S) : direction x = direction y ↔ x = y ∨ x = -y := by
  change mk ℝ _ _ = mk ℝ _ _ ↔ _
  rw [mk_eq_mk_iff']; constructor
  · rintro ⟨c, eq⟩
    have h : |c| = 1 := by simpa [norm_smul, norm_eq_of_mem_sphere x,
      norm_eq_of_mem_sphere y, Real.norm_eq_abs] using congrArg norm eq
    rcases (abs_eq zero_le_one).mp h with rfl | rfl
    · exact Or.inl (Subtype.ext (eq.symm.trans (one_smul ℝ _)))
    · exact Or.inr (Subtype.ext (eq.symm.trans (neg_one_smul ℝ _)))
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul ℝ _⟩
    · exact ⟨-1, neg_one_smul ℝ _⟩
private lemma cover : IsQuotientCoveringMap (direction (E := E)) (sphere (0 : ℝ) 1) where
  toIsQuotientMap := by
    let N : {v : E // v ≠ 0} → S := Prod.fst ∘ homeomorphUnitSphereProd E
    have hN : Continuous N := continuous_fst.comp (homeomorphUnitSphereProd E).continuous
    apply IsQuotientMap.of_comp hN direction.continuous
    have eq : direction ∘ N = mk' ℝ := by
      funext v; apply (mk_eq_mk_iff' ..).mpr
      exact ⟨‖v.val‖⁻¹, by change _ = (1 : ℝ) • ‖v.val‖⁻¹ • v.val; simp⟩
    rw [eq]; exact isQuotientMap_mk'
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := by
    intro x y; rw [direction_orbit]; constructor
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨-1, Subtype.ext (neg_one_smul ℝ _)⟩
    · rintro ⟨r, e⟩; rcases sign_cases r with rfl | rfl
      · exact Or.inl (e.symm.trans (one_smul _ _))
      · exact Or.inr (e.symm.trans (Subtype.ext (neg_one_smul ℝ _)))
  disjoint x := by
    obtain ⟨U, V, ou, ov, hx, hn, sep⟩ := t2_separation (ne_neg_of_mem_unit_sphere ℝ x)
    refine ⟨U ∩ (fun v : S ↦ -v) ⁻¹' V, (ou.inter (ov.preimage continuous_neg)).mem_nhds
      ⟨hx, hn⟩, ?_⟩
    intro r h; rcases sign_cases r with e | rfl
    · exact e
    · obtain ⟨_, ⟨v, hv, rfl⟩, hs⟩ := h
      have e : (-1 : sphere (0 : ℝ) 1) • v = -v := Subtype.ext (neg_one_smul ℝ _)
      exact (Set.disjoint_left.mp sep (e ▸ hs.1 : -v ∈ U) hv.2).elim

private lemma radial (k : ℕ) (dim : Module.finrank ℝ E = 2 * k + 1) (F : C(S, S)) :
    ∃ x : S, direction (F x) = direction x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let V (x : S) : E := (F x).val - (inner ℝ (F x).val x.val) • x.val
  have cont : Continuous V := by unfold V; fun_prop
  have orth (x : S) : inner ℝ (V x) x.val = 0 := by
    simp [V, inner_sub_left, real_inner_smul_left,
      norm_eq_of_mem_sphere x]
  obtain ⟨x, h⟩ := MathlibExt.Geometry.Manifold.HairyBallWanted.hairyBall_even_sphere_ambient
    dim V cont orth
  exact ⟨x, (mk_eq_mk_iff' ..).mpr ⟨_, (sub_eq_zero.mp h).symm⟩⟩

/-- **A self-map of an even-dimensional sphere meets the identity or its antipode.**
For a continuous self-map of the unit sphere in a real inner product space of dimension
$2k+1$, some unit vector is sent either to itself or to its negative. This includes $k=0$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 2, p. 155 (the even-sphere assertion). -/
public theorem sphere_alternative (k : ℕ) (dim : Module.finrank ℝ E = 2 * k + 1) (F : C(S, S)) :
    ∃ x : S, F x = x ∨ F x = -x := by
  obtain ⟨x, h⟩ := radial k dim F; exact ⟨x, (direction_orbit ..).mp h⟩

/-- **A continuous choice of a line on an even sphere takes a radial value.**
Assign a real line in the ambient space continuously to each unit vector on an even sphere.
Some assigned line is the span of its argument. No relation between the lines assigned
to opposite arguments is required.

Source: Derived from the even-dimensional problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 2, p. 155. -/
public theorem radial_line (k : ℕ) (dim : Module.finrank ℝ E = 2 * k + 1) (L : C(S, ℙ ℝ E)) :
    ∃ x : S, L x = mk ℝ x.val (ne_zero_of_mem_unit_sphere x) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let a : S := (homeomorphUnitSphereProd E ⟨u, hu⟩).1
  by_cases h : k = 0
  · have d : Module.finrank ℝ E = 1 := by omega
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' a.val (ne_zero_of_mem_unit_sphere a)).mp d
      (L a).rep
    exact ⟨a, (mk_rep (L a)).symm.trans ((mk_eq_mk_iff' ..).mpr ⟨r, hr⟩)⟩
  · have : SimplyConnectedSpace S := simplyConnectedSpace_sphere_of_three_le_finrank (by omega)
    have : LocallyPathConnectedSpace ({0}ᶜ : Set E) :=
      (isClosed_singleton (X := E) (x := 0)).isOpen_compl.locallyPathConnectedSpace
    have : LocallyPathConnectedSpace (S × Ioi (0 : ℝ)) :=
      (homeomorphUnitSphereProd E).locallyPathConnectedSpace
    have : LocallyPathConnectedSpace S :=
      (isQuotientMap_fst (Y := Ioi (0 : ℝ))).locallyPathConnectedSpace
    obtain ⟨v, hv⟩ := (cover (E := E)).surjective (L a)
    obtain ⟨F, ⟨_, lifts⟩, _⟩ := (cover (E := E)).isCoveringMap.existsUnique_continuousMap_lifts
      L a v hv
    obtain ⟨x, hx⟩ := radial k dim F
    exact ⟨x, (congrFun lifts x).symm.trans hx⟩

/-- **Every continuous self-map of even-dimensional real projective space fixes a line.**
If the ambient real inner product space has dimension $2k+1$, every continuous map from
its space of lines to itself fixes a projective point; the map need not come from a
linear transformation.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 2, p. 155 (the even real projective space assertion). -/
public theorem fixed_line (k : ℕ) (dim : Module.finrank ℝ E = 2 * k + 1) (f : C(ℙ ℝ E, ℙ ℝ E)) :
    ∃ L, f L = L := by
  obtain ⟨x, hx⟩ := radial_line k dim (f.comp direction); exact ⟨direction x, hx⟩

end ProjectiveCoincidence
end

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ProjectiveTorus.Orbits
import Mathlib.Tactic

/-!
# Isotropy and the complete gluing relation for a projective torus action
-/

public noncomputable section
open Set Function Convexity Complex Projectivization
open scoped LinearAlgebra.Projectivization
namespace Topology.ProjectiveTorus

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma has_positive (t : StdSimplex ℝ ι) : ∃ i, 0 < t.weights i := by
  obtain ⟨i,hi⟩ := t.support_weights_nonempty
  exact ⟨i,lt_of_le_of_ne (t.weights_nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp hi))⟩

lemma same_assembly (t : StdSimplex ℝ ι) (g h : ι → Circle) : assemble t g = assemble t h ↔
    ∃ c : Circle, ∀ i, 0 < t.weights i → g i = c*h i := by
  rw [assemble,assemble,mk_eq_mk_iff']; constructor
  · rintro ⟨c,eq⟩
    have term (i : ι) (pos : 0 < t.weights i) : (g i : ℂ) = c*(h i : ℂ) := by
      have e := congrFun eq i
      change c*((h i : ℂ)*amplitude t i) = (g i : ℂ)*amplitude t i at e
      rw [← mul_assoc] at e; exact mul_right_cancel₀ (amplitude_ne.mpr pos) e.symm
    obtain ⟨i,hi⟩ := has_positive t; have unit := congrArg norm (term i hi)
    rw [norm_mul,Circle.norm_coe,Circle.norm_coe,mul_one] at unit
    exact ⟨⟨c,mem_sphere_zero_iff_norm.mpr unit.symm⟩,fun j pos => Subtype.ext (term j pos)⟩
  · rintro ⟨c,hc⟩; use (c : ℂ); funext i
    change (c : ℂ)*((h i : ℂ)*amplitude t i) = (g i : ℂ)*amplitude t i
    by_cases pos : 0 < t.weights i
    · rw [hc i pos,Circle.coe_mul,mul_assoc]
    · have zero := not_ne_iff.mp (mt amplitude_ne.mp pos); simp [zero]

/-- **Projective isotropy means a single common phase on the nonzero coordinates.**
A tuple of unit phases fixes a complex projective point exactly when its entries agree on
the positive-weight support. Entries outside that support are entirely unrestricted.

Source: Computing the isotropy groups is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
-/
theorem isotropy (p : ℙ ℂ (ι → ℂ)) (g : ι → Circle) : g ∈ MulAction.stabilizer (ι → Circle) p ↔
    ∃ c : Circle, ∀ i, 0 < (weights p).weights i → g i = c := by
  rw [MulAction.mem_stabilizer_iff]; obtain ⟨h,e⟩ := representation p
  conv_lhs => rw [← e, rotate_assemble,same_assembly]
  apply exists_congr; intro c; apply forall_congr'; intro i; apply imp_congr_right; intro _
  exact mul_left_inj (h i)

/-- **Weights and phases reconstruct complex projective space by a closed quotient.**
Given nonnegative weights summing to one and one phase per coordinate, take the line through
the phased square roots. This is a continuous closed quotient map. Two inputs represent the
same point exactly when their weights agree and their phases on its support differ by one
common phase; no relation on phases at zero coordinates is imposed.

Source: Derived here for the orbit and isotropy problems posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
-/
theorem reconstruction :
    let f := fun u : StdSimplex ℝ ι × (ι → Circle) => assemble u.1 u.2
    IsQuotientMap f ∧ IsClosedMap f ∧ ∀ u v, f u = f v ↔ u.1 = v.1 ∧
      ∃ c : Circle, ∀ i, 0 < u.1.weights i → u.2 i = c*v.2 i := by
  intro f
  have onto : Surjective f := fun p => by obtain ⟨g,h⟩ := representation p; exact ⟨(_,g),h⟩
  refine ⟨.of_surjective_continuous onto continuous_assemble, continuous_assemble.isClosedMap,?_⟩
  rintro ⟨s,g⟩ ⟨t,h⟩; change assemble s g = assemble t h ↔ _; constructor
  · intro eq; have wt := congrArg weights eq; rw [section_read.2,section_read.2] at wt
    subst t; exact ⟨rfl,(same_assembly _ _ _).mp eq⟩
  · rintro ⟨e,k⟩; change s = t at e; subst t; exact (same_assembly _ _ _).mpr k

omit [Fintype ι] in
lemma ineffective [Finite ι] (g : ι → Circle) : (∀ p : ℙ ℂ (ι → ℂ), g • p = p) ↔
    ∀ i j, g i = g j := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro h; by_cases emp : IsEmpty ι
    · intro i; exact isEmptyElim i
    · have : Nonempty ι := not_isEmpty_iff.mp emp
      let v : ι → ℂ := fun _ => 1
      have nz : v ≠ 0 := fun eq => one_ne_zero (congrFun eq (Classical.arbitrary ι))
      obtain ⟨c,k⟩ := (isotropy (mk ℂ v nz) g).mp (h _)
      intro i j; exact (k i ((support_read v nz i).mpr one_ne_zero)).trans
        (k j ((support_read v nz j).mpr one_ne_zero)).symm
  · intro eq p; obtain ⟨i,_⟩ := has_positive (weights p)
    exact (isotropy p g).mpr ⟨g i,fun j _ => eq j i⟩

end Topology.ProjectiveTorus

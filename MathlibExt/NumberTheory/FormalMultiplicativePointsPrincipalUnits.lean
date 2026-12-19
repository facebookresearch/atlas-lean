/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.PrincipalUnits
public import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Tactic

/-!
# Multiplicative formal points in the maximal ideal

In the coordinate $x=u-1$, multiplication of units becomes $x+y+xy$. The adic topology
makes the unit group an open subspace of the ring, so these coordinates and their inverse
are continuous. The recurrence for signed integer multiplication becomes the recurrence
for powers in the unit group.
-/

namespace MathlibExt.NumberTheory
open IsLocalRing

/-- **Multiplicative formal points identify topologically with the principal units.**
For the multiplicative formal law $x+y+xy$ on the maximal ideal, $x\mapsto1+x$ is a
homeomorphism onto the kernel of reduction of units. Its inverse subtracts one. Under this
change of coordinates, multiplication by an integer on formal points is the power map.

Source: Andrew V. Sutherland, MIT 18.786 *Number Theory II*, Spring 2018, Lecture 32,
Example 32.10, p. 6, <https://math.mit.edu/classes/18.786/2018/LectureNotes32.pdf>.
Only the multiplicative case is treated; it holds for any local ring with its maximal-ideal-adic
topology, and this generality is derived here. -/
public theorem formal_multiplicative_points_principal_units (R : Type*) [CommRing R]
    [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R] (had : IsAdic (maximalIdeal R)) :
    let U := (Units.map (residue R : R →* ResidueField R)).ker
    let op (x y : maximalIdeal R) : maximalIdeal R :=
      ⟨x.val + y.val + x.val*y.val,(maximalIdeal R).add_mem ((maximalIdeal R).add_mem x.prop y.prop)
        ((maximalIdeal R).mul_mem_left _ y.prop)⟩
    ∃ e : maximalIdeal R ≃ₜ U, (∀ x, ((e x).val : R) = 1 + x.val) ∧
      (∀ u, (e.symm u).val = (u.val : R) - 1) ∧ (∀ x y, e (op x y) = e x * e y) ∧
      ∀ x, ∃! f : ℤ → maximalIdeal R, f 0 = 0 ∧ (∀ n, f (n+1) = op (f n) x) ∧
        ∀ n, e (f n) = e x ^ n := by
  classical
  intro U op
  have openU := IsOpenUnits.of_isAdic had (by
    rw [← Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
  let emb := openU.isOpenEmbedding_unitsVal.isEmbedding
  have sur (x : maximalIdeal R) : ∃ u : U, (u.val : R)=1+x.val := by
    obtain ⟨v,hv,eq⟩ := exists_mem_principalUnits_coe_sub_one_eq (R := R) (k := 1) le_rfl
      (show x.val ∈ maximalIdeal R ^ 1 by simp)
    refine ⟨⟨v,by change v∈(Units.map _).ker; rwa [← principalUnits_one_eq_ker_map_residue]⟩,?_⟩
    linear_combination eq
  choose f hf using sur
  let g (u : U) : maximalIdeal R := ⟨(u.val:R)-1,by
    have h : u.val∈principalUnits R 1 := by rw [principalUnits_one_eq_ker_map_residue]; exact u.prop
    simpa [mem_principalUnits_iff] using h⟩
  let e : maximalIdeal R ≃ₜ U :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ Subtype.ext (by change ((f x).val:R)-1=x.val; rw [hf]; ring)
      right_inv := fun u ↦ Subtype.ext (Units.ext (by rw [hf]; dsimp [g]; ring))
      continuous_toFun := by
        apply continuous_induced_rng.mpr; apply emb.continuous_iff.mpr
        change Continuous (fun x ↦ ((f x).val:R)); simp_rw [hf]; fun_prop
      continuous_invFun := by dsimp [g]; fun_prop }
  have law (x y) : e (op x y)=e x*e y := by
    apply Subtype.ext; apply Units.ext; change ((f (op x y)).val:R)=((f x).val:R)*((f y).val:R)
    rw [hf,hf,hf]; dsimp [op]; ring
  refine ⟨e,hf,fun _ ↦ rfl,law,fun x ↦ ?_⟩
  let f' (n : ℤ) := e.symm (e x ^ n)
  refine ⟨f',⟨?_,?_,fun n ↦ e.apply_symm_apply _⟩,fun y hy ↦ funext (fun n ↦ e.injective ?_)⟩
  · apply e.injective; rw [show e (f' 0)=e x ^ (0:ℤ) from e.apply_symm_apply _,zpow_zero]
    apply Subtype.ext; apply Units.ext; change (1:R)=((f 0).val:R); rw [hf]; simp
  · intro n; apply e.injective; simp [f',law,zpow_add_one]
  · exact (hy.2.2 n).trans (e.apply_symm_apply _).symm

end MathlibExt.NumberTheory

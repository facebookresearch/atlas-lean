/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.IntervalTensor.Cells
import Mathlib.Tactic

/-!
# The oriented boundary formulas on the tensor cylinder
-/

public noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex Preadditive
open scoped TensorProduct
namespace ChainComplex.IntervalTensor
universe u
variable {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ)

private abbrev F := curriedTensor (ModuleCat.{u} R)
private abbrev inc := ιTensorObj (interval R) C

private lemma inc_vertex_d (n : ℕ) :
    inc C 0 (n + 1) (n + 1) (by omega) ≫ (tensor R C).d (n + 1) n =
    ((F (R := R)).obj ((interval R).X 0)).map (C.d (n + 1) n) ≫ inc C 0 n n (by omega) := by
  rw [mapBifunctor.d_eq, comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by decide), zero_add,
    mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.down ℕ).Rel (n + 1) n by rfl) _
      (by dsimp; omega)]
  apply one_smul

lemma vertex_d (b : Bool) (n : ℕ) : vertex C b (n + 1) ≫ (tensor R C).d (n + 1) n =
    C.d (n + 1) n ≫ vertex C b n := by
  rw [vertex, Category.assoc, inc_vertex_d]; rfl

private lemma inc_edge_d_zero :
    inc C 1 0 1 rfl ≫ (tensor R C).d 1 0 =
    ((F (R := R)).map ((interval R).d 1 0)).app (C.X 0) ≫ inc C 0 0 0 rfl := by
  rw [mapBifunctor.d_eq, comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by decide), add_zero,
    mapBifunctor.d₁_eq (interval R) C F (.down ℕ) (show (ComplexShape.down ℕ).Rel 1 0 by rfl)
      0 0 rfl]
  apply one_smul

private lemma inc_edge_d (n : ℕ) :
    inc C 1 (n + 1) (n + 2) (by omega) ≫ (tensor R C).d (n + 2) (n + 1) =
    ((F (R := R)).map ((interval R).d 1 0)).app (C.X (n + 1)) ≫ inc C 0 (n + 1) (n + 1) (by omega) -
    ((F (R := R)).obj ((interval R).X 1)).map (C.d (n + 1) n) ≫ inc C 1 n (n + 1) (by omega) := by
  rw [mapBifunctor.d_eq, comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel 1 0 by rfl) _ _ (by dsimp; omega),
    mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.down ℕ).Rel (n + 1) n by rfl) _
      (by dsimp; omega)]
  change (1 : ℤˣ) • _ + (-1 : ℤˣ) • _ = _
  simp [sub_eq_add_neg]

private lemma boundary_one : ((interval R).d 1 0) (1 : R) = point R true - point R false := by
  rw [show (interval R).d 1 0 = boundary R 0 from ChainComplex.of_d (cells R) (boundary R) 0]; rfl

lemma edge_d_zero : edge C 0 ≫ (tensor R C).d 1 0 = vertex C true 0 - vertex C false 0 := by
  rw [edge, Category.assoc, inc_edge_d_zero]; ext x
  change inc C 0 0 0 rfl (((interval R).d 1 0 (1 : R)) ⊗ₜ[R] x) = _
  rw [boundary_one, TensorProduct.sub_tmul, map_sub]; rfl

/-- **The tensor edge differential is the endpoint difference minus the edge on the boundary.**
Write $e$ for the oriented edge of the interval, and $v_0,v_1$ for its vertices. In the
nonnegative chain complex $I\otimes C$, the boundary of $e\otimes c$ is
$v_1\otimes c-v_0\otimes c-e\otimes dc$ when $c$ has positive degree; the last term is absent
in degree zero. The minus sign comes from the odd degree of the interval edge.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280, for the integral interval-tensor correspondence. The formula
spells out its differential over a commutative coefficient ring. -/
lemma edge_d_succ (n : ℕ) : edge C (n + 1) ≫ (tensor R C).d (n + 2) (n + 1) =
    vertex C true (n + 1) - vertex C false (n + 1) - C.d (n + 1) n ≫ edge C n := by
  rw [edge, Category.assoc, inc_edge_d, comp_sub]; ext x
  change inc C 0 (n + 1) (n + 1) _ (((interval R).d 1 0 (1 : R)) ⊗ₜ[R] x) - _ = _
  rw [boundary_one, TensorProduct.sub_tmul, map_sub]; rfl

@[expose] def endpoint (b : Bool) : C ⟶ tensor R C := ChainComplex.ofHom (vertex C b) (vertex_d C b)

@[simp] lemma endpoint_f (b : Bool) (n : ℕ) : (endpoint C b).f n = vertex C b n := rfl

end ChainComplex.IntervalTensor

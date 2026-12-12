/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Tactic.Group

/-!
# Splitting evaluation of maps to a topological group

We normalize on the right: if $z$ is the marked point, the based factor of $f$ sends
$x$ to $f(x)f(z)^{-1}$. The order matters for a nonabelian target. Compact-open
continuity of translation by a varying constant does not require local compactness
of the source or joint continuity of evaluation at a varying source point.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.A, Exercise 1, printed p. 426.
-/

public noncomputable section

open ContinuousMap

namespace ContinuousMap.MarkedGroup

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

abbrev evaluation (z : X) : C(X, G) →* G := (Pi.evalMonoidHom _ z).comp coeFnMonoidHom
abbrev Based (z : X) (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :=
  (evaluation (G := G) z).ker

@[expose] def normalized (z : X) (f : C(X, G)) : Based z G :=
  ⟨MulOpposite.op (f z)⁻¹ • f, show f z * (f z)⁻¹ = 1 from mul_inv_cancel _⟩

@[simp] theorem normalized_apply (z : X) (f : C(X, G)) (x : X) :
    (normalized z f).val x = f x * (f z)⁻¹ := by rfl

/-- **Evaluation at a fixed point splits the compact-open space of group-valued maps.**
For any space with a chosen point $z$ and any topological group $G$, continuous maps
to $G$ are homeomorphic to the product of the subspace of maps taking $z$ to the
identity and $G$. The coordinates of $f$ are $x\mapsto f(x)f(z)^{-1}$ and $f(z)$;
the inverse multiplies a based map on the right by the specified constant.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.A, Exercise 1, p. 426, for free and based homotopies into a group.
The compact-open homeomorphism without a local compactness hypothesis is derived here. -/
def coordinates (z : X) : C(X, G) ≃ₜ Based z G × G where
  toFun f := (normalized z f, f z)
  invFun p := MulOpposite.op p.2 • p.1.val
  left_inv f := ContinuousMap.ext fun x => by change f x * (f z)⁻¹ * f z = _; group
  right_inv := by
    rintro ⟨u, g⟩; have hz : u.val z = 1 := u.2
    apply Prod.ext
    · apply Subtype.ext; ext x
      change u.val x * g * (u.val z * g)⁻¹ = u.val x; rw [hz, one_mul]; group
    · change u.val z * g = g; simp [hz]
  continuous_toFun := by
    have a : Continuous (fun f : C(X, G) => MulOpposite.op (f z)⁻¹) :=
      MulOpposite.continuous_op.comp (continuous_eval_const z).inv
    have b : Continuous (fun f : C(X, G) => MulOpposite.op (f z)⁻¹ • f) := a.smul continuous_id
    exact (b.subtype_mk (fun f => (normalized z f).2)).prodMk (continuous_eval_const z)
  continuous_invFun := (MulOpposite.continuous_op.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)

@[simp] theorem coordinates_apply (z : X) (f : C(X, G)) :
    coordinates z f = (normalized z f, f z) := by unfold coordinates; rfl
@[simp] theorem coordinates_symm_apply (z : X) (p : Based z G × G) (x : X) :
    (coordinates z).symm p x = p.1.val x * p.2 := by unfold coordinates; rfl

/-- **Multiplication in marked mapping-space coordinates twists by conjugation.**
For continuous maps $f,h$ from a marked space $(X,z)$ to a topological group, the
based factor of their pointwise product at $x$ is the based factor of $f$ times the
conjugate of the based factor of $h$ by $f(z)$. Their values at $z$ multiply in order.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.A, Exercise 1, p. 426, for free and based homotopies into a group.
The noncommutative coordinate law is derived here. -/
theorem coordinates_mul (z : X) (f h : C(X, G)) :
    (∀ x, (normalized z (f * h)).val x = (normalized z f).val x *
      (f z * (normalized z h).val x * (f z)⁻¹)) ∧ evaluation z (f * h) = f z * h z := by
  refine ⟨fun x => ?_, rfl⟩; simp only [normalized_apply, mul_apply]; group

@[expose] def extension (z : X) : GroupExtension (Based z G) C(X, G) G where
  inl := (Based z G).subtype
  rightHom := evaluation z
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := Subgroup.range_subtype (Based z G)
  rightHom_surjective g := ⟨const X g, rfl⟩

@[expose] def constants (z : X) : (extension (G := G) z).Splitting where
  toFun g := const X g
  map_one' := by rfl
  map_mul' _ _ := by rfl
  rightInverse_rightHom _ := by rfl

/-- **The mapping group is a semidirect product of based maps and constants.**
For maps from a marked space into a topological group, evaluation and the constant-map
section form a split group extension. The semidirect product sends a pair $(u,g)$ to
$x\mapsto u(x)g$, exactly the inverse of the compact-open coordinate homeomorphism.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.A, Exercise 1, p. 426, for free and based homotopies into a group.
The split group extension with this specific coordinate comparison is derived here. -/
theorem semidirect_coordinates (z : X)
    (p : SemidirectProduct (Based z G) G (constants (G := G) z).conjAct) :
    (constants z).semidirectProductMulEquiv p = (coordinates z).symm (p.left, p.right) := by
  unfold coordinates; rfl

end ContinuousMap.MarkedGroup

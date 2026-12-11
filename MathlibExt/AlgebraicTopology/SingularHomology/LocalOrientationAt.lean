/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.LocalGerm
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Integral local orientations at a point

The two orientations are classes in the actual top local homology group, not an auxiliary
copy of a two-element set. Their transport does not choose a positive class.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  local orientations and the construction preceding Proposition 3.25, p. 234.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Topology Set

universe u

namespace AlgebraicTopology

/-- **Integral generators of local homology at a point.**
For a space $M$, a point $x$ and a degree $n\ge0$, take the elements of the integral group
$H_n(M,M\setminus\{x\};\mathbb Z)$ whose integer multiples exhaust that group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 234, for local orientations on a manifold. The same generator
condition on other pointed spaces is used here. -/
abbrev LocalOrientationAt (n : ℕ) (M : TopCat.{u}) (x : M) :=
  {a : localSingularHomology singularIntegralCoefficients n M x // AddSubgroup.zmultiples a = ⊤}

/-- **Local orientation of a manifold at a point.**
Let $M$ be a Hausdorff topological $n$-manifold without boundary, with $n\ge0$. A local
orientation at $x\in M$ is a class in $H_n(M,M\setminus\{x\};\mathbb Z)$ whose integer
multiples form the whole group. The Hausdorff and locally Euclidean hypotheses specify the
domain of the definition.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 231 for the manifold convention and p. 234 for local orientations. -/
abbrev ManifoldLocalOrientationAt (n : ℕ) (M : TopCat.{u}) [_hausdorff : T2Space M]
    [_charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :=
  LocalOrientationAt n M x

namespace LocalOrientationAt

variable {n : ℕ} {X Y Z : TopCat.{u}} {x : X}

private lemma generates_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    {a : A} (ha : AddSubgroup.zmultiples a = ⊤) : AddSubgroup.zmultiples (e a) = ⊤ := by
  change AddSubgroup.zmultiples (e.toAddMonoidHom a) = ⊤
  rw [← e.toAddMonoidHom.map_zmultiples, ha, AddSubgroup.map_top_of_surjective _ e.surjective]

-- Reversing the choice does not change the cyclic subgroup it generates.
def opposite (a : LocalOrientationAt n X x) : LocalOrientationAt n X x :=
  ⟨-a.val, AddSubgroup.zmultiples_neg.trans a.property⟩

@[simp] theorem opposite_val (a : LocalOrientationAt n X x) : (opposite a).val = -a.val := by
  unfold opposite; rfl

/-- **Transport of local orientations through a sheet.**
Suppose $f$ sends a neighborhood of $x$ homeomorphically onto an open neighborhood of
$f(x)$ and both points are closed. The induced isomorphism of degree-$n$ integral local
homology groups gives a bijection of their sets of local generators, without choosing a
generator or an orientation on either space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 234, for the local orientation transported through a sheet of the
orientation cover. The bijection for general local homeomorphism germs is derived here. -/
def transport (f : X → Y) (x : X) (hf : IsLocalHomeomorphOn f {x}) (cx : IsClosed ({x} : Set X))
    (cy : IsClosed ({f x} : Set Y)) (n : ℕ) :
    LocalOrientationAt n X x ≃ LocalOrientationAt n Y (f x) :=
  let e := (LocalHomologyGerm.transport singularIntegralCoefficients n f x hf cx
    cy).addCommGroupIsoToAddEquiv
  e.toEquiv.subtypeEquiv fun a => ⟨generates_map e, fun h => by simpa using generates_map e.symm h⟩

@[simp] theorem transport_val (f : X → Y) (hf : IsLocalHomeomorphOn f {x}) (cx cy)
    (a : LocalOrientationAt n X x) :
    (transport f x hf cx cy n a).val =
      (LocalHomologyGerm.transport singularIntegralCoefficients n f x hf cx cy).hom a.val := by
  unfold transport; rfl

@[simp] theorem transport_opposite (f : X → Y) (hf : IsLocalHomeomorphOn f {x}) (cx cy)
    (a : LocalOrientationAt n X x) : transport f x hf cx cy n (opposite a) =
      opposite (transport f x hf cx cy n a) := by
  apply Subtype.ext; simp

theorem transport_comp (f : X → Y) (g : Y → Z) (hf : IsLocalHomeomorphOn f {x})
    (hg : IsLocalHomeomorphOn g {f x}) (cx cy cz) (a : LocalOrientationAt n X x) :
    transport g (f x) hg cy cz n (transport f x hf cx cy n a) =
      transport (g ∘ f) x (hg.comp hf (by simp)) cx cz n a := by
  apply Subtype.ext; simp only [transport_val]
  exact ConcreteCategory.congr_hom (congrArg Iso.hom
    (LocalHomologyGerm.transport_comp singularIntegralCoefficients n f g x hf hg cx cy cz)) a.val

private def chartCoordinate {M : TopCat.{0}} (n : ℕ) [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    (localSingularHomology singularIntegralCoefficients n M x) ≃+ ℤ := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := chartAt E x
  let t : e.target := ⟨e x, e.map_source (mem_chart_source _ _)⟩
  let j : TopCat.of e.target ⟶ M := TopCat.ofHom
    ⟨e.target.domRestrict e.symm, e.symm.isOpenEmbedding_restrict.continuous⟩
  have hj : IsOpenEmbedding j := e.symm.isOpenEmbedding_restrict
  let F := relativeSingularHomologyFunctor AddCommGrpCat.{0} singularIntegralCoefficients n
  let m := F.map (puncturedPairMap j t fun _ => hj.injective.ne)
  have := isIso_localSingularHomologyMap_of_isOpenEmbedding singularIntegralCoefficients n j hj t
    isClosed_singleton
  have ht : j t = x := e.left_inv (mem_chart_source _ _)
  let l := eqToIso (congrArg (localSingularHomology singularIntegralCoefficients n M) ht.symm) ≪≫
    (asIso m).symm ≪≫
    openEuclideanLocalHomologyIso singularIntegralCoefficients n n e.open_target t ≪≫
    eqToIso (ite_eq_left rfl)
  exact l.addCommGroupIsoToAddEquiv.trans AddEquiv.ulift

private lemma int_gen_unit (a : ℤ) : AddSubgroup.zmultiples a = ⊤ ↔ IsUnit a := by
  rw [isUnit_iff_dvd_one, ← Int.mem_zmultiples_iff]
  refine ⟨fun h => h ▸ AddSubgroup.mem_top 1, fun h => ?_⟩
  rw [← top_le_iff, ← Int.zmultiples_one, AddSubgroup.zmultiples_le]; exact h

private def signs {M : TopCat.{0}} (n : ℕ) [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (x : M) : LocalOrientationAt n M x ≃ ℤˣ :=
  let e := chartCoordinate n x
  { toFun := fun a => ((int_gen_unit _).mp (generates_map e a.property)).unit
    invFun := fun s => ⟨e.symm s.val, generates_map e.symm ((int_gen_unit _).mpr s.isUnit)⟩
    left_inv := fun a => by apply Subtype.ext; simp
    right_inv := fun s => by apply Units.ext; simp }

/-- **The two integral local orientations of a manifold at a point.**
At each point of a Hausdorff topological $n$-manifold without boundary, for $n\ge0$, the
set of generators of its top integral local homology group has exactly two elements. Given
one choice $a$, the other is $-a$. No global orientability assumption is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 234, for the integral generators and the two points of the
orientation fiber. -/
theorem two_choices {M : TopCat.{0}} (n : ℕ) [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (x : M) : Nat.card (LocalOrientationAt n M x) = 2 ∧
      ∀ a b : LocalOrientationAt n M x, b ≠ a ↔ b = opposite a := by
  let s := signs n x
  refine ⟨(Nat.card_congr s).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]), ?_⟩
  intro a b
  have h : s (opposite a) = -s a := by apply Units.ext; simp [s, signs, opposite]
  calc
    b ≠ a ↔ s b ≠ s a := not_congr s.injective.eq_iff.symm
    _ ↔ s b = -s a := Int.units_ne_iff_eq_neg
    _ ↔ b = opposite a := by rw [← h]; exact s.injective.eq_iff

end LocalOrientationAt

end AlgebraicTopology

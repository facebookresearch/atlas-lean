/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree
public import MathlibExt.Topology.Sphere.ChordHomotopy
import Mathlib.Tactic

/-!
# Coincidences of sphere maps and radial values of ball fields

A non-antipodal pair of sphere maps admits a normalized straight-line homotopy. Comparing the
induced maps on top reduced homology detects both antipodal coincidences and ordinary coincidences.
In particular a degree-zero sphere map takes both the value of the identity and the value of the
antipodal map, at different points. Normalizing a nowhere-zero vector field on the closed ball
then gives boundary points where the field points radially outward and radially inward.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.2, degree properties (a), (c), (d) and (g),
  pp. 134–135, and Exercise 3, p. 155. Page numbers are printed.
-/

open CategoryTheory NormedSpace
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology.SphereCoincidence

local macro "Sph " n:term:arg : term => `(TopCat.sphere.{0} $n)
local notation "degree" => reducedSphereDegreeEndomorphism

private def down (n : ℕ) (f : Sph n ⟶ Sph n) :
    C(Sph n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨fun x ↦ (f x).down, continuous_uliftDown.comp f.hom.continuous⟩

private def liftedChord {n : ℕ} (f g : Sph n ⟶ Sph n)
    (h : ∀ x, g x ≠ sphereAntipodalMap n (f x)) : TopCat.Homotopy f g := by
  let H := chordHomotopyRel (down n f) (down n g) (fun x he ↦ h x (ULift.down_injective he))
  exact (ContinuousMap.Homotopy.refl (⟨ULift.up, continuous_uliftUp⟩ : C(_, Sph n))).comp
    H.toHomotopy

/-- **Unequal sphere degrees force an antipodal coincidence.**
Let $f,g:S^n\to S^n$ be continuous. If their endomorphisms of the coefficient group $R$ in
top reduced homology differ, then $g(x)=-f(x)$ for some $x\in S^n$. Here $n$ may be zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143),
author's online edition, §2.2, degree properties (c) and (g), pp. 134–135, for integral homotopy
invariance and the normalized segment argument. The comparison of two maps for an arbitrary
abelian coefficient group is derived here. -/
public theorem exists_antipodal_of_degree_ne {n : ℕ} (R : AddCommGrpCat.{0}) (f g : Sph n ⟶ Sph n)
    (h : degree R n f ≠ degree R n g) : ∃ x, g x = sphereAntipodalMap n (f x) := by
  by_contra! hn
  exact h (reducedSphereDegreeEndomorphism_eq_of_homotopy R n (liftedChord f g hn))

/-- **Comparison with the antipodal degree forces agreement.**
Let $f,g:S^n\to S^n$ be continuous and let $a$ be the antipodal map. If $a\circ f$ and $g$
induce different endomorphisms on top reduced homology with coefficients in an abelian group
$R$, there is some $x$ with $g(x)=f(x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143),
author's online edition, §2.2, degree property (g), pp. 134–135, for the comparison of a
fixed-point-free self-map with the antipodal map. The two-map version is derived here. -/
public theorem exists_eq_of_antipodal_degree_ne {n : ℕ} (R : AddCommGrpCat.{0})
    (f g : Sph n ⟶ Sph n) (h : degree R n (f ≫ sphereAntipodalMap n) ≠ degree R n g) :
    ∃ x, g x = f x := by
  obtain ⟨x, hx⟩ := exists_antipodal_of_degree_ne R _ g h
  exact ⟨x, hx.trans (sphereAntipodalHomeo_apply_apply n (f x))⟩

/-- **Zero and nonzero degree force coincidences of both signs.**
Suppose $f,g:S^n\to S^n$ act respectively nontrivially and trivially on top reduced homology
with coefficients in the same abelian group $R$. There are distinct points $x,y$ with
$g(x)=f(x)$ and $g(y)=-f(y)$. No assumption on the parity of $n$ is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=164),
author's online edition, §2.2, Exercise 3, p. 155, poses the integral case with $f$ the identity
in positive sphere dimension. The reduced case in dimension zero, the nonzero-degree comparison
map and arbitrary abelian coefficients are derived here. -/
public theorem coincidences_of_degree_zero {n : ℕ} (R : AddCommGrpCat.{0}) (f g : Sph n ⟶ Sph n)
    (hf : degree R n f ≠ 0) (hg : degree R n g = 0) :
    ∃ x y, x ≠ y ∧ g x = f x ∧ g y = sphereAntipodalMap n (f y) := by
  obtain ⟨x, hx⟩ := exists_eq_of_antipodal_degree_ne R f g (by
    rw [hg]; intro h; apply hf
    have hh := reducedSphereDegreeEndomorphism_comp R n (f ≫ sphereAntipodalMap n)
      (sphereAntipodalMap n)
    rwa [Category.assoc, sphereAntipodalMap_comp_self, Category.comp_id, h, Limits.zero_comp] at hh)
  obtain ⟨y, hy⟩ := exists_antipodal_of_degree_ne R f g (by rwa [hg])
  refine ⟨x, y, ?_, hx, hy⟩
  rintro rfl
  exact ne_neg_of_mem_unit_sphere ℝ (f x).down (congrArg ULift.down (hx.symm.trans hy))

/-- **A degree-zero sphere map fixes one point and negates another.**
If $f:S^n\to S^n$ induces zero on top reduced homology with a nontrivial abelian coefficient
group, then there are distinct points $x,y$ of the sphere with $f(x)=x$ and $f(y)=-y$.
In particular this applies to a self-map of integral degree zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=164),
author's online edition, §2.2, Exercise 3, p. 155, poses the integral degree-zero assertion for
positive-dimensional spheres. The reduced formulation, including dimension zero and nontrivial
abelian coefficients, is derived here. -/
public theorem fixed_and_antipodal_of_degree_zero {n : ℕ} (R : AddCommGrpCat.{0}) [Nontrivial R]
    (f : Sph n ⟶ Sph n) (h : degree R n f = 0) :
    ∃ x y, x ≠ y ∧ f x = x ∧ f y = sphereAntipodalMap n y := by
  apply coincidences_of_degree_zero R (𝟙 _) f _ h
  rw [reducedSphereDegreeEndomorphism_id R n]
  intro he; obtain ⟨x, hx⟩ := exists_ne (0 : R); exact hx (ConcreteCategory.congr_hom he x)

local notation "Euc" n => EuclideanSpace ℝ (Fin (n + 1))

private lemma boundary_degree_zero (R : AddCommGrpCat.{0}) {n : ℕ}
    (v : TopCat.disk.{0} (n + 1) ⟶ Sph n) :
    degree R n (TopCat.diskBoundaryInclusion (n + 1) ≫ v) = 0 := by
  let : ContractibleSpace (Metric.closedBall (0 : Euc n) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  let : ContractibleSpace (TopCat.disk.{0} (n + 1)) := Homeomorph.ulift.contractibleSpace
  exact reducedSphereDegreeEndomorphism_eq_zero_of_factorization R n _ _ rfl
    (isZero_reducedSingularHomology_of_contractible AddCommGrpCat R n (TopCat.disk.{0} (n + 1)))

/-- **A nowhere-zero ball field has outward and inward radial boundary values.**
Let $F$ be a continuous nowhere-zero vector field on the closed unit ball in $\mathbb R^{n+1}$.
There are distinct unit vectors $x,y$ with $F(x)=\lVert F(x)\rVert x$ and
$F(y)=-\lVert F(y)\rVert y$. Both scalar magnitudes are positive.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=164),
author's online edition, §2.2, Exercise 3, p. 155, poses the radial conclusion for a
nonvanishing field. The two scalars are written as norms here. -/
public theorem radial_boundary_values (n : ℕ) (F : C(Metric.closedBall (0 : Euc n) 1, Euc n))
    (h : ∀ x, F x ≠ 0) : ∃ x y : Metric.closedBall (0 : Euc n) 1,
      x ≠ y ∧ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧ F x = ‖F x‖ • x.val ∧ F y = -(‖F y‖ • y.val) := by
  let v : TopCat.disk.{0} (n + 1) ⟶ Sph n := TopCat.ofHom
    ⟨fun z ↦ ULift.up (unitMap F h z.down),
      continuous_uliftUp.comp ((unitMap F h).continuous.comp continuous_uliftDown)⟩
  let i := TopCat.diskBoundaryInclusion.{0} (n + 1)
  obtain ⟨x, y, hxy, hx, hy⟩ := fixed_and_antipodal_of_degree_zero (AddCommGrpCat.of ℤ) _
    (boundary_degree_zero _ v)
  let x' := (i x).down
  let y' := (i y).down
  have hx' : NormedSpace.normalize (F x') = x.down.val :=
    congrArg (fun z : Sph n ↦ z.down.val) hx
  have hy' : NormedSpace.normalize (F y') = -y.down.val :=
    congrArg (fun z : Sph n ↦ z.down.val) hy
  have separate : x' ≠ y' := fun he ↦ hxy (ULift.down_injective (Subtype.ext
    (congrArg (fun z : Metric.closedBall (0 : Euc n) 1 ↦ z.val) he)))
  refine ⟨x', y', separate,
    norm_eq_of_mem_sphere x.down, norm_eq_of_mem_sphere y.down, ?_, ?_⟩
  · exact (norm_smul_normalize _).symm.trans (congrArg (fun z ↦ ‖F x'‖ • z) hx')
  · change F y' = -(‖F y'‖ • y.down.val)
    rw [← smul_neg, ← hy', norm_smul_normalize]

end AlgebraicTopology.SphereCoincidence

end

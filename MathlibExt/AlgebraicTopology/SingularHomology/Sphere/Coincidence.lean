/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree
public import Mathlib.Analysis.Normed.Module.Normalize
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

section Chord

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

local notation "S" => Metric.sphere (0 : E) 1

private def unitMap (v : C(X, E)) (h : ∀ x, v x ≠ 0) : C(X, S) where
  toFun x := ⟨NormedSpace.normalize (v x), mem_sphere_zero_iff_norm.mpr (norm_normalize (h x))⟩
  continuous_toFun := Continuous.subtype_mk
    ((v.continuous.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (h x)).smul v.continuous) _

private def chord (f g : C(X, S)) : C(I × X, E) where
  toFun z := AffineMap.lineMap (f z.2 : E) (g z.2 : E) (z.1 : ℝ)
  continuous_toFun := by simp only [AffineMap.lineMap_apply_module]; fun_prop

private lemma chord_ne_zero (f g : C(X, S)) (h : ∀ x, g x ≠ -f x) (z : I × X) :
    chord f g z ≠ 0 := by
  intro hz
  have hs := lineMap_mem_segment ℝ (f z.2 : E) (g z.2 : E) z.1.prop
  change chord f g z ∈ _ at hs
  rw [hz, mem_segment_iff_sameRay, zero_sub, sub_zero] at hs
  apply h z.2; apply Subtype.ext
  exact ((sameRay_iff_of_norm_eq (by rw [norm_neg, norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere])).mp hs).symm

/-- **A homotopy between sphere-valued maps that are nowhere antipodal.**
Let $f,g:X\to S(E)$ be continuous maps to the unit sphere in a real normed vector space. If
$g(x)\ne-f(x)$ for every $x$, normalizing the segments from $f(x)$ to $g(x)$ gives a continuous
homotopy from $f$ to $g$, stationary wherever the two maps agree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143),
author's online edition, §2.2, proof of degree property (g), pp. 134–135, for the normalized
segment homotopy to the antipodal map. The two-map relative version for normed spaces is derived
here. -/
public def chordHomotopyRel (f g : C(X, S)) (h : ∀ x, g x ≠ -f x) :
    f.HomotopyRel g {x | f x = g x} where
  toContinuousMap := unitMap (chord f g) (chord_ne_zero f g h)
  map_zero_left x := by
    apply Subtype.ext
    change NormedSpace.normalize (AffineMap.lineMap (f x : E) (g x : E) (0 : ℝ)) = _
    simp [normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (f x))]
  map_one_left x := by
    apply Subtype.ext
    change NormedSpace.normalize (AffineMap.lineMap (f x : E) (g x : E) (1 : ℝ)) = _
    simp [normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (g x))]
  prop' t x hx := by
    change f x = g x at hx
    apply Subtype.ext
    change NormedSpace.normalize (AffineMap.lineMap (f x : E) (g x : E) (t : ℝ)) = (f x : E)
    rw [← hx, AffineMap.lineMap_same_apply,
      normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]

/-- **Coordinates along the relative sphere homotopy.**
At time $t$ and point $x$, the sphere homotopy for nowhere-antipodal $f,g$ has ambient value
$((1-t)f(x)+tg(x))/\lVert(1-t)f(x)+tg(x)\rVert$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143),
author's online edition, §2.2, proof of property (g), pp. 134–135. The formula there has the
antipodal map as its second endpoint; the two-map formula is derived here. -/
public theorem chordHomotopyRel_apply (f g : C(X, S)) (h : ∀ x, g x ≠ -f x) (t : I) (x : X) :
    ((chordHomotopyRel f g h (t, x) : S) : E) =
      NormedSpace.normalize ((1 - (t : ℝ)) • (f x : E) + (t : ℝ) • (g x : E)) := by
  change NormedSpace.normalize (AffineMap.lineMap _ _ _) = _
  rw [AffineMap.lineMap_apply_module]

end Chord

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
author's online edition, §2.2, Exercise 3, p. 155, poses the integral case with $f$ the identity.
The nonzero-degree comparison map and arbitrary abelian coefficients are derived here. -/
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
group, then for distinct points $x,y$ of the sphere one has $f(x)=x$ and $f(y)=-y$.
In particular this applies to a self-map of integral degree zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=164),
author's online edition, §2.2, Exercise 3, p. 155, poses the integral degree-zero assertion.
The formulation with a nontrivial coefficient group is derived here. -/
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

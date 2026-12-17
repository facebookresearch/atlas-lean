/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree

/-!
# The integer degree of a sphere self-map

The integral degree determines the action on top reduced homology with every abelian
coefficient group. Degrees multiply under composition, so a self-homotopy equivalence
of the sphere has degree $1$ or $-1$.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  “Degree”, properties (a), (c), and (d), p. 134. Page numbers here are those of that edition.
-/

public section

open CategoryTheory

namespace AlgebraicTopology

variable {n : ℕ}

/-- **Integer degree of a sphere self-map.** For $f:S^n\to S^n$, the degree is the image of
$1$ under the endomorphism of $\mathbb Z$ obtained from $f_*$ on the top reduced integral
homology of the sphere. Reduced homology gives the definition also for $n=0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, “Degree”, p. 134, for the positive-dimensional integral definition. -/
@[expose] noncomputable def sphereIntegerDegree
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) : ℤ :=
  reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) n f (1 : ℤ)

/-- **The same integer acts on all coefficients.** For a sphere self-map $f$ and an abelian
group $G$, identify $\widetilde H_n(S^n;G)$ with $G$. The induced endomorphism sends each
$g\in G$ to $\deg(f)\,g$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, “Degree”, p. 134, for positive-dimensional spheres with integral
coefficients. -/
theorem reducedSphereDegreeEndomorphism_apply_eq_zsmul (G : AddCommGrpCat.{0})
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (g : G) :
    reducedSphereDegreeEndomorphism G n f g = sphereIntegerDegree f • g := by
  have h := ConcreteCategory.congr_hom
    (reducedSphereDegreeEndomorphism_naturality_coefficient (AddCommGrpCat.asHom g) n f) (1 : ℤ)
  change reducedSphereDegreeEndomorphism G n f ((1 : ℤ) • g) = sphereIntegerDegree f • g at h
  simpa only [one_zsmul] using h

@[simp]
theorem sphereIntegerDegree_id (n : ℕ) : sphereIntegerDegree (𝟙 (TopCat.sphere.{0} n)) = 1 := by
  simp [sphereIntegerDegree, reducedSphereDegreeEndomorphism_id]

/-- **Degree of a composite.** If $f,g:S^n\to S^n$, then
$\deg(g\circ f)=\deg(f)\deg(g)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, property (d), p. 134, for positive-dimensional spheres. -/
theorem sphereIntegerDegree_comp (f g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    sphereIntegerDegree (f ≫ g) = sphereIntegerDegree f * sphereIntegerDegree g := by
  change reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) n (f ≫ g) 1 = _
  rw [reducedSphereDegreeEndomorphism_comp, AddCommGrpCat.comp_apply,
    reducedSphereDegreeEndomorphism_apply_eq_zsmul _ g]
  exact mul_comm _ _

theorem sphereIntegerDegree_eq_of_homotopy {f g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (h : TopCat.Homotopy f g) : sphereIntegerDegree f = sphereIntegerDegree g :=
  congrArg (fun a : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => a (1 : ℤ))
    (reducedSphereDegreeEndomorphism_eq_of_homotopy _ n h)

/-- **A sphere homotopy equivalence has degree one or minus one.** A self-homotopy equivalence
of $S^n$ induces multiplication by $1$ or $-1$ on top reduced integral homology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, property (d), p. 134, for positive-dimensional spheres. -/
theorem sphereIntegerDegree_eq_one_or_neg_one_of_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv (TopCat.sphere.{0} n) (TopCat.sphere.{0} n)) :
    sphereIntegerDegree (TopCat.ofHom e.toFun) = 1 ∨
      sphereIntegerDegree (TopCat.ofHom e.toFun) = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (v := sphereIntegerDegree (TopCat.ofHom e.invFun)) <| calc
    _ = sphereIntegerDegree (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) :=
      (sphereIntegerDegree_comp _ _).symm
    _ = sphereIntegerDegree (𝟙 (TopCat.sphere n)) :=
      sphereIntegerDegree_eq_of_homotopy e.left_inv.some
    _ = 1 := sphereIntegerDegree_id n

end AlgebraicTopology

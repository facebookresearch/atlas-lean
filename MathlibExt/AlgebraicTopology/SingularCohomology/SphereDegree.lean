/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomEvaluation
public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree
import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveSplitting
import MathlibExt.Algebra.Module.PIDProjectiveSubmodule
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-! # Pullback on the top singular cohomology of an oriented sphere -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology
namespace AlgebraicTopology.SphereCohomology

/- Transfer the PID submodule theorem along the equivalence between abelian groups and
integer modules. No chain group is assumed finitely generated. -/
private lemma projective_subobject {A B : AddCommGrpCat.{0}} (f : A ⟶ B) [Mono f] [Projective B] :
    Projective A := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  have : Projective (ModuleCat.of ℤ B) := (F.asEquivalence.map_projective_iff _).mp
    (inferInstanceAs (Projective B))
  have : Module.Projective ℤ B := (ModuleCat.of ℤ B).projective_of_module_projective
  let l := f.hom.toIntLinearMap
  have := Module.Projective.submodule_of_isPrincipalIdealRing l.range
  have := Module.Projective.of_equiv' (LinearEquiv.ofInjective l
    ((AddCommGrpCat.mono_iff_injective f).mp inferInstance)).symm
  exact (F.asEquivalence.map_projective_iff (ModuleCat.of ℤ A)).mpr inferInstance

private def split (n : ℕ) : Splitting (singularIntegralChainFunctor.obj (TopCat.sphere.{0} n)) := by
  let X := TopCat.sphere.{0} n
  let K := singularIntegralChainFunctor.obj X
  let Z := singularIntegralCoefficients.{0}
  have hp (k : ℕ) : Projective (K.X k) := inferInstanceAs (Projective (∐ fun _ :
    (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk k)) => singularIntegralCoefficients.{0}))
  apply Splitting.ofProjectiveImagesAndHomology
  · intro i; exact projective_subobject (Abelian.image.ι (K.d i ((ComplexShape.down ℕ).next i)))
  · intro k; by_cases hk : k = 0
    · subst k; by_cases hn : n = 0
      · subst n; exact Projective.of_iso (sphereZeroH0Iso Z).symm inferInstance
      · exact Projective.of_iso (spherePositiveH0Iso Z n hn).symm inferInstance
    · by_cases e : k = n
      · subst k; exact Projective.of_iso (sphereHomologyDiagonalIso Z n hk).symm inferInstance
      · exact (isZero_sphereHomology_of_ne Z n k hk e).projective

variable (G : AddCommGrpCat.{0})

/-- **Sphere cohomology evaluates on integral homology with arbitrary abelian coefficients.**
For an $m$-sphere and any abelian group $G$, evaluation on cycles identifies each singular
cohomology group $H^k(S^m;G)$ with $\operatorname{Hom}(H_k(S^m;\mathbb Z),G)$. Pullback of
a class evaluates on a homology class by first pushing that homology class forward. This holds
for maps which need not preserve a basepoint, and does not require field coefficients.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, pp. 191–192 and 198 (evaluation), and §2.1, Corollary 2.14, p. 114 (sphere homology),
for the problem posed as an exercise in §3.1, Exercise 9, p. 205. -/
def evaluation (m k : ℕ) :
    (singularCohomologyFunctor G k).obj (op (TopCat.sphere.{0} m)) ≅
      AddCommGrpCat.of (singularIntegralHomology k (TopCat.sphere.{0} m) ⟶ G) :=
  (split m).homEvaluation G k

lemma evaluation_cycle (m k : ℕ)
    (a : ((singularCochainComplexFunctor G).obj (op (TopCat.sphere.{0} m))).cycles k)
    (b : (singularIntegralChainFunctor.obj (TopCat.sphere.{0} m)).cycles k) :
    let K := singularIntegralChainFunctor.obj (TopCat.sphere.{0} m)
    let C := (singularCochainComplexFunctor G).obj (op (TopCat.sphere.{0} m))
    (evaluation G m k).hom (C.homologyπ k a) (K.homologyπ k b) =
      (show K.X k ⟶ G from C.iCycles k a) (K.iCycles k b) :=
  (split m).homEvaluation_cycle G k a b

lemma evaluation_pullback {m n : ℕ} (f : TopCat.sphere.{0} m ⟶ TopCat.sphere.{0} n) (k : ℕ)
    (a : (singularCohomologyFunctor G k).obj (op (TopCat.sphere.{0} n)))
    (b : singularIntegralHomology k (TopCat.sphere.{0} m)) :
    (evaluation G m k).hom ((singularCohomologyFunctor G k).map f.op a) b =
      (evaluation G n k).hom a ((singularIntegralHomologyFunctor k).map f b) :=
  (split m).homEvaluation_naturality G (split n) (singularIntegralChainFunctor.map f) k a b

/-- **Evaluation at the oriented fundamental class gives a top cohomology coordinate.**
For $n>0$, the oriented integral fundamental class of the sphere gives an additive
isomorphism $H^n(S^n;G)\cong G$ by evaluation. The orientation is the one used to define
the integral homological degree, not an independent choice of a cohomology generator.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, Exercise 9, p. 205, using the integral degree of §2.2, p. 134. -/
def coordinate (n : ℕ) (hn : n ≠ 0) :
    (singularCohomologyFunctor G n).obj (op (TopCat.sphere.{0} n)) ≅ G :=
  evaluation G n n ≪≫ (preadditiveYoneda.obj G).mapIso
    (sphereHomologyDiagonalIso singularIntegralCoefficients n hn).symm.op ≪≫
    (AddCommGrpCat.uliftZMultiplesAddEquiv G).toAddCommGrpIso

lemma coordinate_apply (n : ℕ) (hn : n ≠ 0)
    (a : (singularCohomologyFunctor G n).obj (op (TopCat.sphere.{0} n))) :
    (coordinate G n hn).hom a = (evaluation G n n).hom a
      ((sphereHomologyDiagonalIso singularIntegralCoefficients n hn).inv (ULift.up (1 : ℤ))) := by
  unfold coordinate; rfl

private def fundamental (n : ℕ) (hn : n ≠ 0) : singularIntegralHomology n (TopCat.sphere.{0} n) :=
  (sphereHomologyDiagonalIso singularIntegralCoefficients n hn).inv (ULift.up (1 : ℤ))

private lemma push_fundamental (n : ℕ) (hn : n ≠ 0) (f : TopCat.sphere.{0} n ⟶ TopCat.sphere n) :
    (singularIntegralHomologyFunctor n).map f (fundamental n hn) =
      (reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) n f (1 : ℤ)) • fundamental n hn := by
  let Z := singularIntegralCoefficients.{0}
  let c := reducedSingularHomologyFunctorIso AddCommGrpCat.{0} Z n hn
  let e := reducedSphereHomologyIso Z n
  let a : AddCommGrpCat.of ℤ ⟶ Z := AddCommGrpCat.asHom (ULift.up (1 : ℤ))
  let D := reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) n f (1 : ℤ)
  have scale := ConcreteCategory.congr_hom
    (reducedSphereDegreeEndomorphism_naturality_coefficient a n f) (1 : ℤ)
  change reducedSphereDegreeEndomorphism Z n f ((1 : ℤ) • ULift.up (1 : ℤ)) =
    D • ULift.up (1 : ℤ) at scale
  rw [one_zsmul] at scale
  have nat := ConcreteCategory.congr_hom (c.hom.naturality f) (e.inv (ULift.up (1 : ℤ)))
  have ev := (e.addCommGroupIsoToAddEquiv.injective (show e.hom
      ((reducedSingularHomologyFunctor AddCommGrpCat.{0} Z n).map f (e.inv (ULift.up (1 : ℤ)))) =
      e.hom (D • e.inv (ULift.up (1 : ℤ))) by rw [map_zsmul, Iso.inv_hom_id_apply]; exact scale))
  change (singularIntegralHomologyFunctor n).map f ((c.app _).hom (e.inv _)) =
    D • (c.app _).hom (e.inv _)
  exact nat.symm.trans ((congrArg ((c.app _).hom) ev).trans (map_zsmul _ _ _))

/-- **A sphere self-map acts on top cohomology by its integer degree.**
Let $n>0$ and $f:S^n\to S^n$ be continuous, of degree $d$ in integral homology. For any
abelian group $G$, the actual pullback sends every $a\in H^n(S^n;G)$ to $d\,a$. This uses
ordinary cohomology in positive dimension. On $S^0$ the ordinary degree-zero group instead
has two independent component values.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, Exercise 9, p. 205; §2.2, p. 134, for integral degree. -/
theorem pullback_eq_degree_smul (n : ℕ) (hn : n ≠ 0)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere n)
    (a : (singularCohomologyFunctor G n).obj (op (TopCat.sphere.{0} n))) :
    (singularCohomologyFunctor G n).map f.op a =
      (reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) n f (1 : ℤ)) • a := by
  let e := coordinate G n hn
  apply e.addCommGroupIsoToAddEquiv.injective
  rw [map_zsmul]; change (evaluation G n n).hom ((singularCohomologyFunctor G n).map f.op a)
    (fundamental n hn) = _ • (evaluation G n n).hom a (fundamental n hn)
  rw [evaluation_pullback, push_fundamental, map_zsmul]

end AlgebraicTopology.SphereCohomology

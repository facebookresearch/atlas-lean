/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.HomologyCoproducts
public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Singular homology splits over path components

A singular simplex has path-connected image, so it lies in a single path
component. Hence the singular simplicial set of a space is the coproduct of the
singular simplicial sets of its path components, and the singular chain complex
and the singular homology split in the same way.

## Main results

* `TopCat.pathComponentSubspace`, `TopCat.pathComponentι`: a path component as a
  subspace, and its inclusion.
* `TopCat.toSSetPathComponentCofanIsColimit`: the singular simplicial set is the
  coproduct of those of the path components.
* `AlgebraicTopology.singularChainComplexPathComponentCofanIsColimit`: the same
  for singular chain complexes with any coefficients.
* `AlgebraicTopology.isIso_sigmaDesc_singularHomology_pathComponents`: singular
  homology with coefficients in an abelian group is the direct sum of the
  homology of the path components.
* `AlgebraicTopology.isIso_sigmaDesc_singularHomologyℤ_pathComponents`: the
  integral case.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Proposition 2.6,
  p. 109. Page numbers here are those of that edition.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits

namespace TopCat

variable (X : TopCat.{w})

/-- **A path component as a subspace.** For a topological space $X$ and a path
component $c$ of $X$, the space of points of $X$ that lie in $c$, with the
subspace topology. -/
def pathComponentSubspace (c : ZerothHomotopy X) : TopCat.{w} :=
  TopCat.of {x : X // ZerothHomotopy.mk x = c}

/-- **The inclusion of a path component.** For a topological space $X$ and a
path component $c$ of $X$, the inclusion of the subspace $c$ into $X$. -/
def pathComponentι (c : ZerothHomotopy X) : pathComponentSubspace X c ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

@[simp]
lemma pathComponentι_apply (c : ZerothHomotopy X) (x : pathComponentSubspace X c) :
    pathComponentι X c x = x.1 :=
  rfl

/-- **A path component is path-connected.** Each path component of a
topological space, with the subspace topology, is a path-connected space. -/
instance instPathConnectedSpacePathComponentSubspace (c : ZerothHomotopy X) :
    PathConnectedSpace (pathComponentSubspace X c) := by
  induction c using ZerothHomotopy.rec with
  | mk x =>
    have h : ({y : X | ZerothHomotopy.mk y = ZerothHomotopy.mk x} : Set X) =
        pathComponent x :=
      ZerothHomotopy.preimage_singleton_eq_pathComponent x
    have hc : IsPathConnected
        ({y : X | ZerothHomotopy.mk y = ZerothHomotopy.mk x} : Set X) :=
      h ▸ isPathConnected_pathComponent
    exact isPathConnected_iff_pathConnectedSpace.mp hc

/-- **A map from a path-connected space stays in one path component.** For a
continuous map $f \colon D \to X$ from a path-connected space $D$ and points
$a, b \in D$, the points $f(a)$ and $f(b)$ lie in the same path component of
$X$. -/
lemma zerothHomotopy_mk_eq_of_pathConnectedSpace {D : Type*} [TopologicalSpace D]
    [PathConnectedSpace D] (f : C(D, X)) (a b : D) :
    ZerothHomotopy.mk (f a) = ZerothHomotopy.mk (f b) :=
  ZerothHomotopy.sound ((PathConnectedSpace.somePath a b).map f.continuous)

/-- **Singular simplices split over path components.** For a topological space
$X$, the singular simplicial set of $X$ is the coproduct of the singular
simplicial sets of the path components of $X$, with the maps induced by their
inclusions as coproduct inclusions: every singular simplex of $X$ is the image
of a unique singular simplex of a unique path component.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.6, p. 109, for the fact that each singular
simplex lies in one path component. -/
noncomputable def toSSetPathComponentCofanIsColimit :
    IsColimit (Cofan.mk (toSSet.obj X)
      (fun c => toSSet.map (pathComponentι X c))) := by
  apply evaluationJointlyReflectsColimits
  intro n
  have hEvalEquiv :=
    Cofan.isColimitMapCoconeEquiv (SSet.evaluation.obj n)
      (fun c => toSSet.obj (pathComponentSubspace X c))
      (Cofan.mk (toSSet.obj X) (fun c => toSSet.map (pathComponentι X c)))
  suffices h : IsColimit
      (Cofan.mk ((toSSet.obj X).obj n)
        (fun c => (toSSet.map (pathComponentι X c)).app n)) from
    hEvalEquiv.symm h
  refine ((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mpr ?_).some
  let D := Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))
  let d₀ : D := Classical.arbitrary D
  let E := fun c => toSSetObjEquiv (pathComponentSubspace X c) n
  let EX := toSSetObjEquiv X n
  have hmap : ∀ (c : ZerothHomotopy X) (x : (toSSet.obj (pathComponentSubspace X c)).obj n),
      EX ((toSSet.map (pathComponentι X c)).app n x) =
        (ContinuousMap.mk Subtype.val continuous_subtype_val).comp (E c x) :=
    fun _ _ => rfl
  constructor
  · rintro ⟨c, x⟩ ⟨c', x'⟩ hxx
    have hE : EX ((toSSet.map (pathComponentι X c)).app n x) =
        EX ((toSSet.map (pathComponentι X c')).app n x') := congrArg EX hxx
    rw [hmap, hmap] at hE
    have hval : ∀ d : D, ((E c x) d).1 = ((E c' x') d).1 := fun d =>
      congrArg (fun f : C(D, X) => f d) hE
    have hcc : c = c' := ((E c x) d₀).2.symm.trans ((hval d₀).symm ▸ ((E c' x') d₀).2)
    subst hcc
    have hxx' : E c x = E c x' := ContinuousMap.ext fun d => Subtype.ext (hval d)
    rw [(E c).injective hxx']
  · intro y
    let τ : C(D, X) := EX y
    let c : ZerothHomotopy X := ZerothHomotopy.mk (τ d₀)
    let σ : C(D, pathComponentSubspace X c) :=
      ⟨fun d => ⟨τ d, zerothHomotopy_mk_eq_of_pathConnectedSpace X τ d d₀⟩,
        τ.continuous.subtype_mk _⟩
    refine ⟨⟨c, (E c).symm σ⟩, EX.injective ?_⟩
    change EX ((toSSet.map (pathComponentι X c)).app n ((E c).symm σ)) = τ
    rw [hmap, Equiv.apply_symm_apply]
    rfl

end TopCat

namespace AlgebraicTopology

section Chains

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  (X : TopCat.{w})

/-- **Singular chains split over path components.** For a topological space $X$
and coefficients $R$ in a preadditive category with coproducts, the singular
chain complex $C_\bullet(X; R)$ is the coproduct of the singular chain complexes
$C_\bullet(X_c; R)$ of the path components $X_c$ of $X$, with the chain maps
induced by the inclusions $X_c \to X$ as coproduct inclusions.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.6, p. 109, for the integral chain-group
splitting and its compatibility with the boundary maps. -/
noncomputable def singularChainComplexPathComponentCofanIsColimit (R : C) :
    IsColimit (Cofan.mk (((singularChainComplexFunctor C).obj R).obj X)
      (fun c => ((singularChainComplexFunctor C).obj R).map (TopCat.pathComponentι X c))) :=
  (isColimitMapCoconeCofanMkEquiv ((SSet.chainComplexFunctor C).obj R) _ _)
    (isColimitOfPreserves ((SSet.chainComplexFunctor C).obj R)
      (TopCat.toSSetPathComponentCofanIsColimit X))

end Chains

section Homology

variable (X : TopCat.{w})

/-- **Singular homology splits over path components, as a colimit.** For a
topological space $X$, an abelian group $R$ and $n \ge 0$, the group
$H_n(X; R)$, with the maps $H_n(X_c; R) \to H_n(X; R)$ induced by the
inclusions of the path components $X_c$ of $X$, is a coproduct of the groups
$H_n(X_c; R)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 2.6, p. 109, for the case of integer coefficients. -/
noncomputable def singularHomologyPathComponentCofanIsColimit
    (R : AddCommGrpCat.{w}) (n : ℕ) :
    IsColimit (Cofan.mk (((singularHomologyFunctor AddCommGrpCat.{w} n).obj R).obj X)
      (fun c => ((singularHomologyFunctor AddCommGrpCat.{w} n).obj R).map
        (TopCat.pathComponentι X c))) :=
  (isColimitMapCoconeCofanMkEquiv
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{w} (ComplexShape.down ℕ) n) _ _)
    (isColimitOfPreserves
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{w} (ComplexShape.down ℕ) n)
      (singularChainComplexPathComponentCofanIsColimit X R))

/-- **The splitting isomorphism for singular homology over path components.** For a
topological space $X$ with path components $X_c$, an abelian group $R$ and
$n \ge 0$, the inclusions $X_c \to X$ induce an isomorphism
$\bigoplus_c H_n(X_c; R) \cong H_n(X; R)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 2.6, p. 109, for the case of integer coefficients. -/
noncomputable def singularHomologyPathComponentsIso (R : AddCommGrpCat.{w}) (n : ℕ) :
    (∐ fun c : ZerothHomotopy X => ((singularHomologyFunctor AddCommGrpCat.{w} n).obj R).obj
        (TopCat.pathComponentSubspace X c)) ≅
      ((singularHomologyFunctor AddCommGrpCat.{w} n).obj R).obj X :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (singularHomologyPathComponentCofanIsColimit X R n)

@[reassoc (attr := simp)]
lemma ι_singularHomologyPathComponentsIso_hom (R : AddCommGrpCat.{w}) (n : ℕ)
    (c : ZerothHomotopy X) :
    Sigma.ι _ c ≫ (singularHomologyPathComponentsIso X R n).hom =
      ((singularHomologyFunctor AddCommGrpCat.{w} n).obj R).map (TopCat.pathComponentι X c) :=
  colimit.comp_coconePointUniqueUpToIso_hom _ (Discrete.mk c)

/-- **The summand inclusions induce an isomorphism on singular homology.** For a
topological space $X$ with path components $X_c$, an abelian group $R$ and
$n \ge 0$, the homomorphism $\bigoplus_c H_n(X_c; R) \to H_n(X; R)$ whose
restriction to each summand is induced by the inclusion $X_c \to X$ is an
isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 2.6, p. 109, for the case of integer coefficients. -/
theorem isIso_sigmaDesc_singularHomology_pathComponents (R : AddCommGrpCat.{w}) (n : ℕ) :
    IsIso (Sigma.desc fun c : ZerothHomotopy X =>
      ((singularHomologyFunctor AddCommGrpCat.{w} n).obj R).map
        (TopCat.pathComponentι X c)) := by
  have h : (Sigma.desc fun c : ZerothHomotopy X =>
      ((singularHomologyFunctor AddCommGrpCat.{w} n).obj R).map
        (TopCat.pathComponentι X c)) = (singularHomologyPathComponentsIso X R n).hom := by
    ext c
    simp
  rw [h]
  infer_instance

/-- **Integral singular homology is the direct sum over path components.** For
a topological space $X$ with path components $X_c$ and $n \ge 0$, the
homomorphism $\bigoplus_c H_n(X_c; \mathbb{Z}) \to H_n(X; \mathbb{Z})$ whose
restriction to each summand is induced by the inclusion $X_c \to X$ is an
isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 2.6, p. 109. -/
theorem isIso_sigmaDesc_singularHomologyℤ_pathComponents (X : TopCat.{0}) (n : ℕ) :
    IsIso (Sigma.desc fun c : ZerothHomotopy X =>
      (singularHomologyℤFunctor n).map (TopCat.pathComponentι X c)) :=
  isIso_sigmaDesc_singularHomology_pathComponents X (AddCommGrpCat.of ℤ) n

end Homology

end AlgebraicTopology

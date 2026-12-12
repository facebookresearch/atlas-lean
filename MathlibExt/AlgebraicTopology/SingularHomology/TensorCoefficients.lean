/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import MathlibExt.Algebra.Category.Grp.MonoidalPreadditive
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import MathlibExt.AlgebraicTopology.LinearChains

/-!
# Tensor coefficients in relative singular chains

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  p. 153, and §3.A, p. 261. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology
open scoped Simplicial TensorProduct

namespace AlgebraicTopology.RelativeTensor

universe u

variable (G : AddCommGrpCat.{u})

abbrev tensorChains := (tensorRight G).mapHomologicalComplex (.down ℕ)

private def absoluteIso : singularIntegralChainFunctor.{u} ⋙ tensorChains G ≅
    (singularChainComplexFunctor AddCommGrpCat.{u}).obj G :=
  Functor.isoWhiskerLeft TopCat.toSSet
    (SSet.chainComplexFunctorObjCompMapIso (tensorRight G) singularIntegralCoefficients.{u}) ≪≫
  (singularChainComplexFunctor AddCommGrpCat.{u}).mapIso (λ_ G)

private def component (P : TopPair.{u}) :
    (tensorChains G).obj ((relativeSingularChainFunctor _ singularIntegralCoefficients.{u}).obj P) ≅
      (relativeSingularChainFunctor _ G).obj P :=
  PreservesCokernel.iso (tensorChains G) (singularIntegralChainFunctor.map P.map) ≪≫
    cokernel.mapIso _ _ ((absoluteIso G).app P.snd) ((absoluteIso G).app P.fst)
      ((absoluteIso G).hom.naturality P.map)

private lemma quotient_component (P : TopPair.{u}) :
    (tensorChains G).map (relativeSingularChainQuotient _ singularIntegralCoefficients.{u} P) ≫
        (component G P).hom =
      (absoluteIso G).hom.app P.fst ≫ relativeSingularChainQuotient _ G P := by
  dsimp only [component, Iso.trans_hom, cokernel.mapIso_hom, cokernel.map]
  erw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]
  rfl

/-- **Tensoring relative integral singular chains with a coefficient group.**
For an abelian group $G$ and a pair of spaces $(X,A)$, the complex obtained by tensoring
$C_*(X,A;\mathbb Z)$ degreewise with $G$ is naturally isomorphic to $C_*(X,A;G)$.
Naturality is with respect to maps of pairs, with $G$ fixed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.A, p. 261. -/
def chainIso : relativeSingularChainFunctor _ singularIntegralCoefficients.{u} ⋙ tensorChains G ≅
    relativeSingularChainFunctor _ G := NatIso.ofComponents (component G) fun {P Q} f => by
  let E := tensorChains G
  let π := relativeSingularChainQuotient AddCommGrpCat.{u} singularIntegralCoefficients.{u} P
  have : Epi π := (singularPairShortComplex_shortExact _ singularIntegralCoefficients.{u} P).epi_g
  apply (cancel_epi (E.map π)).mp
  change E.map π ≫ E.map _ ≫ _ = E.map π ≫ _ ≫ _
  rw [← Category.assoc (E.map π) (component G P).hom, quotient_component]
  rw [← Category.assoc, ← E.map_comp, relativeSingularChainQuotient_naturality,
    E.map_comp, Category.assoc, quotient_component, Category.assoc,
    relativeSingularChainQuotient_naturality]
  exact (absoluteIso G).hom.naturality_assoc (TopPair.Hom.fst f) _

abbrev simplex (P : TopPair.{u}) (R : AddCommGrpCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌) : R ⟶ (relativeSingularChainFunctor _ R |>.obj P).X n :=
  (TopCat.toSSet.obj P.fst).ιChainComplex σ ≫ (relativeSingularChainQuotient _ R P).f n

private lemma absolute_on_simplex (X : TopCat.{u}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (tensorRight G).map
        ((TopCat.toSSet.obj X).ιChainComplex (R := singularIntegralCoefficients) σ) ≫
        ((absoluteIso G).hom.app X).f n = (λ_ G).hom ≫ (TopCat.toSSet.obj X).ιChainComplex σ := by
  let S := TopCat.toSSet.obj X
  let Z := singularIntegralCoefficients.{u}
  let F := tensorRight G
  change F.map (S.ιChainComplex (R := Z) σ) ≫
    ((SSet.chainComplexFunctorObjCompMapIso F Z).hom.app S).f n ≫
      (((SSet.chainComplexFunctor _).map (λ_ G).hom).app S).f n = _
  rw [← Category.assoc, SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f]
  exact SSet.ιChainComplex_coefficientMap_f _ _ _ _

/-- **Tensor coefficients on a relative singular simplex.**
Let $A$ be a subspace of $X$, let $G$ be an abelian group, and let $\sigma$ be a singular
$n$-simplex in $X$. Write $[\sigma]$ for its image in the integral relative chain group.
For $g\in G$, the relative chain isomorphism sends $[\sigma]\otimes g$ to the relative
simplex with coefficient $g$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.A, p. 261. -/
theorem chainIso_simplex (P : TopPair.{u}) {n : ℕ} (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌) (g : G) :
    ((chainIso G).hom.app P).f n
        (simplex P singularIntegralCoefficients σ (ULift.up (1 : ℤ)) ⊗ₜ[ℤ] g) =
      simplex P G σ g := by
  let Z := singularIntegralCoefficients.{u}
  let F := tensorRight G
  let S := TopCat.toSSet.obj P.fst
  let π := relativeSingularChainQuotient _ Z P
  let e := (component G P).hom
  have hπ := congrArg (fun f => HomologicalComplex.Hom.f f n) (quotient_component G P)
  change F.map (π.f n) ≫ e.f n = ((absoluteIso G).hom.app P.fst).f n ≫ _ at hπ
  have h : F.map (simplex P Z σ) ≫ e.f n = (λ_ G).hom ≫ simplex P G σ := by
    change F.map (S.ιChainComplex σ ≫ π.f n) ≫ _ = _
    erw [F.map_comp, Category.assoc, hπ, ← Category.assoc, absolute_on_simplex]
    exact Category.assoc _ _ _
  have he := ConcreteCategory.congr_hom h ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] g)
  change e.f n (simplex P Z σ (ULift.up (1 : ℤ)) ⊗ₜ[ℤ] g) = simplex P G σ ((1 : ℤ) • g) at he
  rw [one_zsmul] at he
  exact he

/-- **Relative singular homology with coefficients in the tensor model.**
Let $A$ be a subspace of a space $X$, and let $G$ be an abelian group. Put
$Q_k=C_k(X;\mathbb Z)/C_k(A;\mathbb Z)$, with boundary $d_k$ induced by the singular boundary.
On $Q_k\otimes_{\mathbb Z}G$ take the differential $D_k=d_k\otimes\mathrm{id}_G$, with $D_0=0$.
For each $n\geq 0$, the tensor model for $H_n(X,A;G)$ is the abelian group
$\ker D_n/\operatorname{im} D_{n+1}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 153 and §3.A, p. 261. -/
abbrev tensorModelHomology {X : TopCat.{u}} (A : Set X) (n : ℕ) : AddCommGrpCat.{u} :=
  let P := TopPair.ofSubset A
  let S := ((tensorChains G).obj
    ((relativeSingularChainFunctor _ singularIntegralCoefficients.{u}).obj P)).sc n
  AddCommGrpCat.of (S.g.hom.ker ⧸ S.abToCycles.range)

/-- **Relative singular homology with coefficients as a quotient of tensor cycles.**
For a space $X$, a subspace $A\subseteq X$, and an abelian group $G$, form the complex whose
$n$th group is $(C_n(X;\mathbb Z)/C_n(A;\mathbb Z))\otimes_{\mathbb Z} G$ and whose
differential is $d\otimes\mathrm{id}_G$. For every $n\geq 0$, the relative singular homology
group $H_n(X,A;G)$ is isomorphic to the kernel of this differential in degree $n$ modulo the
image of the differential from degree $n+1$. The outgoing differential in degree zero is zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 153 and §3.A, p. 261. -/
def homologyIso {X : TopCat.{u}} (A : Set X) (n : ℕ) :
    (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset A) ≅ tensorModelHomology G A n :=
  (HomologicalComplex.homologyMapIso ((chainIso G).app (TopPair.ofSubset A)) n).symm ≪≫
    ShortComplex.abHomologyIso _

end AlgebraicTopology.RelativeTensor

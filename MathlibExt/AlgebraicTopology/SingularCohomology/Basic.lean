/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Singular cohomology with abelian group coefficients

Apply the linear Hom-cochain construction over the integers to integral singular chains, with
an arbitrary abelian group as target. In degree zero, cocycles factor through integral zeroth
homology, and there are no coboundaries.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  pp. 197–198 (cohomology of spaces) and p. 201 (induced homomorphisms).
  Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicTopology

/-- **Singular cochains with abelian group coefficients.** For an abelian group $G$, the
cochain complex of a space $X$ has group $\operatorname{Hom}(C_n(X;\mathbb Z),G)$ in degree
$n\ge 0$. Its differential is precomposition with the next singular boundary. A continuous
map acts contravariantly by precomposition with the induced chain map.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 197–198 and p. 201. -/
def singularCochainComplexFunctor (G : AddCommGrpCat.{u}) :
    TopCat.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  singularIntegralChainFunctor.op ⋙
    HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat G ⋙
    (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)

@[simp]
lemma singularCochainComplexFunctor_d_apply (G : AddCommGrpCat.{u}) (X : TopCat.{u}) (n : ℕ)
    (φ : (singularIntegralChainFunctor.obj X).X n ⟶ G) :
    ((singularCochainComplexFunctor G).obj (op X)).d n (n + 1) φ =
      (singularIntegralChainFunctor.obj X).d (n + 1) n ≫ φ := rfl

@[simp]
lemma singularCochainComplexFunctor_map_apply (G : AddCommGrpCat.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) (n : ℕ) (φ : (singularIntegralChainFunctor.obj Y).X n ⟶ G) :
    ((singularCochainComplexFunctor G).map f.op).f n φ =
      (singularIntegralChainFunctor.map f).f n ≫ φ := rfl

/-- **Singular cohomology with coefficients in an abelian group.** For $G$ an abelian group
and $n\ge 0$, the functor $H^n(-;G)$ assigns to $X$ the group of singular $n$-cocycles
modulo coboundaries in the complex $\operatorname{Hom}(C_\bullet(X;\mathbb Z),G)$, whose
differential is precomposition with the singular boundary. In degree zero there are no
incoming coboundaries, so $H^0(X;G)$ is the kernel of the first coboundary map. Continuous
maps induce pullbacks.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 197–198 (definition) and p. 201 (pullbacks). -/
def singularCohomologyFunctor (G : AddCommGrpCat.{u}) (n : ℕ) : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  singularCochainComplexFunctor G ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- **Singular cohomology as a quotient of cocycles.** For an abelian group $G$ and $n\ge 0$,
$H^n(X;G)$ is isomorphic to the kernel of the outgoing cochain differential modulo the image
of the incoming differential in that kernel. In degree zero the incoming differential is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 198. -/
def singularCohomologyQuotientIso (G : AddCommGrpCat.{u}) (X : TopCat.{u}) (n : ℕ) :
    let S := (((singularCochainComplexFunctor G).obj (op X)).sc n)
    (singularCohomologyFunctor G n).obj (op X) ≅
      AddCommGrpCat.of (S.g.hom.ker ⧸ S.abToCycles.range) :=
  (((singularCochainComplexFunctor G).obj (op X)).sc n).abHomologyIso

/-- **Zeroth singular cohomology is the kernel of the first coboundary.** For any abelian
group $G$, the group $H^0(X;G)$ is isomorphic to the subgroup of degree-zero cochains
whose coboundary vanishes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 198. -/
def singularCohomologyZeroIsoKernel (G : AddCommGrpCat.{u}) (X : TopCat.{u}) :
    let L := (singularCochainComplexFunctor G).obj (op X)
    (singularCohomologyFunctor G 0).obj (op X) ≅ AddCommGrpCat.of (L.d 0 1).hom.ker := by
  intro L
  exact L.isoHomologyπ₀.symm ≪≫ L.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (L.sc' 0 0 1).abCyclesIso

/-- **Zeroth singular cohomology is the dual of zeroth homology.** For a space $X$ and an
abelian group $G$, there is an isomorphism $H^0(X;G)\cong\operatorname{Hom}(H_0(X;\mathbb Z),G)$
of abelian groups.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 198. -/
def singularCohomologyZeroIsoHom (G : AddCommGrpCat.{u}) (X : TopCat.{u}) :
    (singularCohomologyFunctor G 0).obj (op X) ≅
      AddCommGrpCat.of (singularIntegralHomology 0 X ⟶ G) := by
  let K := singularIntegralChainFunctor.obj X
  let L := (singularCochainComplexFunctor G).obj (op X)
  let p : K.X 0 ⟶ K.homology 0 := K.pOpcycles 0 ≫ K.isoHomologyι₀.inv
  have : Epi p := inferInstanceAs (Epi (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv))
  have hz : K.d 1 0 ≫ p = 0 := by simp [p]
  let S := L.sc' 0 0 1
  have hp : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  refine singularCohomologyZeroIsoKernel G X ≪≫ AddEquiv.toAddCommGrpIso ?_
  change _ ≃+ (K.homology 0 ⟶ G)
  have closed (φ : S.g.hom.ker) : K.d 1 0 ≫ φ.val = 0 := φ.property
  let lift (φ : S.g.hom.ker) : K.homology 0 ⟶ G :=
    K.isoHomologyι₀.hom ≫ K.descOpcycles φ.val 1 hp (closed φ)
  have fac (φ : S.g.hom.ker) : p ≫ lift φ = φ.val := by
    change (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫
      K.isoHomologyι₀.hom ≫ K.descOpcycles φ.val 1 hp (closed φ) = φ.val
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact K.p_descOpcycles φ.val 1 hp (closed φ)
  refine AddEquiv.symm { toFun := fun f => ⟨p ≫ f, ?_⟩
                         invFun := lift
                         left_inv := ?_, right_inv := ?_, map_add' := ?_ }
  · exact ((Category.assoc _ _ f).symm.trans
      ((congrArg (· ≫ f) hz).trans Limits.zero_comp))
  · intro f
    exact (cancel_epi p).mp (fac _)
  · intro φ
    exact Subtype.ext (fac φ)
  · intro f g
    exact Subtype.ext (Preadditive.comp_add ..)

end AlgebraicTopology

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.AcyclicModels.Comparison
public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Analysis.Convex.Contractible

/-!
# Singular chains are free on simplex models

## References

* J. F. Davis and P. Kirk,
  [*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
  §2.7.1, Theorem 2.38 and its singular-chain application, pp. 49–50.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity HomologicalComplex
open scoped Simplicial

namespace AlgebraicTopology.AcyclicModels

universe u
variable (R : Type u) [Ring R]

abbrev singular := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
private abbrev Δt (n : ℕ) := SimplexCategory.toTop.{u}.obj ⦋n⦌
private abbrev labels (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

private def coproductBasis (ι : Type u) :
    Module.Basis ι R (∐ fun _ : ι => ModuleCat.of R R : ModuleCat.{u} R) := by
  classical
  exact Finsupp.basisSingleOne.map ((finsuppLEquivDirectSum R R ι).trans
    (ModuleCat.coprodIsoDirectSum (fun _ : ι => ModuleCat.of R R)).symm.toLinearEquiv)

private lemma coproductBasis_apply (ι : Type u) (i : ι) : coproductBasis R ι i =
    Sigma.ι (fun _ : ι => ModuleCat.of R R) i (1 : R) := by
  classical
  change ((ModuleCat.coprodIsoDirectSum (fun _ : ι => ModuleCat.of R R)).inv)
    ((finsuppLEquivDirectSum R R ι) (Finsupp.single i 1)) = _
  rw [finsuppLEquivDirectSum_single]
  exact ConcreteCategory.congr_hom
    (ModuleCat.lof_coprodIsoDirectSum_inv (fun _ : ι => ModuleCat.of R R) i) 1

private def indices (X : TopCat.{u}) (n : ℕ) : (Σ _ : Unit, Δt n ⟶ X) ≃ labels X n where
  toFun j := ULift.up j.2
  invFun x := ⟨(), x.down⟩
  left_inv := by rintro ⟨⟨⟩, f⟩; rfl
  right_inv := fun _ => rfl

/-- **Ordinary singular chains are free on the identity simplices.**
In each degree a single model generator suffices: the identity of the standard
topological simplex with coefficient one. Its images under all maps from that simplex
are the basis chains of the ordinary singular complex, including degenerate simplices.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, pp. 49–50, for simplex models in the singular-chain applications of Theorem
2.38. The basis of the native module-valued singular chain functor is constructed here. -/
def singularBasis (n : ℕ) : ModelBasis (degree (singular R) n) where
  Index := Unit
  model _ := Δt n
  gen _ := (TopCat.toSSet.obj (Δt n)).ιChainComplex (R := ModuleCat.of R R) (ULift.up (𝟙 (Δt n))) 1
  basis X := (coproductBasis R (labels X n)).reindex (indices X n).symm
  basis_eq X i f := by
    refine ((coproductBasis R (labels X n)).reindex_apply (indices X n).symm ⟨i, f⟩).trans ?_
    refine (coproductBasis_apply R (labels X n) (ULift.up f)).trans ?_
    let g := (TopCat.toSSet.map f).app (.op ⦋n⦌) (ULift.up (𝟙 (Δt n)))
    have eq : g = ULift.up f := congrArg ULift.up (Category.id_comp f)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f) (ModuleCat.of R R)
        (ULift.up (𝟙 (Δt n)))) 1).symm
    exact congrArg (fun j : labels X n =>
      (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) j 1) eq.symm

private lemma simplex_contractible (n : ℕ) : ContractibleSpace (Δt.{u} n) := by
  let ι := Fin (n + 1)
  have : ContractibleSpace (Set.range fun t : StdSimplex ℝ ι => ⇑t.weights) := by
    apply Convex.contractibleSpace _ (Set.range_nonempty _)
    rw [StdSimplex.range_toFun_comp_weights]
    refine (convex_iInter fun i => convex_halfSpace_ge
      (LinearMap.proj i (R := ℝ) (φ := fun _ : ι => ℝ)).isLinear 0).inter ?_
    simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using
      convex_hyperplane (∑ i : ι, LinearMap.proj i (R := ℝ) (φ := fun _ : ι => ℝ)).isLinear 1
  have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph.contractibleSpace
  exact (Homeomorph.ulift : ULift.{u} (StdSimplex ℝ ι) ≃ₜ _).contractibleSpace

/-- **Natural endomorphisms of singular chains are classified up to homotopy by degree zero.**
Every natural endomorphism of zeroth singular homology lifts to a natural endomorphism
of singular chains. Two lifts of the same endomorphism are naturally chain homotopic.
It suffices that the topological simplices are contractible; there is no assumption
that the spaces at which the transformations are evaluated are contractible.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38 and the singular-chain application, pp. 49–50. The endomorphism
form for ordinary singular chains with ring coefficients is derived here. -/
theorem singular_comparison (φ : zeroHomology (singular R) ⟶ zeroHomology (singular R)) :
    (∃ τ : singular R ⟶ singular R, Functor.whiskerRight τ (homologyFunctor _ _ 0) = φ) ∧
    ∀ τ σ : singular R ⟶ singular R, Functor.whiskerRight τ (homologyFunctor _ _ 0) = φ →
      Functor.whiskerRight σ (homologyFunctor _ _ 0) = φ →
      Nonempty (Homotopy (diagramMap τ) (diagramMap σ)) := by
  apply comparison (singularBasis R); intro n i k
  have := simplex_contractible.{u} n
  exact isZero_singularHomology_of_contractible (ModuleCat R) (ModuleCat.of R R) (k + 1)
    (Nat.succ_ne_zero k) (Δt n)

end AlgebraicTopology.AcyclicModels

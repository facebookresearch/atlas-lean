/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.EllipticCurve.SelmerSha
public import MathlibExt.AlgebraicGeometry.EllipticCurve.NeronOggShafarevich
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.Algebra.Group.Subgroup

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve WithZero

/-- The family of all archimedean and nonarchimedean completions of a number field. -/
noncomputable def NumberField.selmerCompletion (K : Type*) [Field K] [NumberField K] :
    InfinitePlace K ⊕ FinitePlace K → Type _
  | .inl v => v.Completion
  | .inr v => v.maximalIdeal.adicCompletion K

noncomputable instance (K : Type*) [Field K] [NumberField K]
    (v : NumberField.InfinitePlace K ⊕ NumberField.FinitePlace K) :
    Field (NumberField.selmerCompletion K v) := by
  cases v <;> unfold NumberField.selmerCompletion <;> infer_instance

noncomputable instance (K : Type*) [Field K] [NumberField K]
    (v : NumberField.InfinitePlace K ⊕ NumberField.FinitePlace K) :
    Algebra K (NumberField.selmerCompletion K v) := by
  cases v <;> unfold NumberField.selmerCompletion <;> infer_instance

/-- Inclusion of inertia, through the decomposition subgroup, into the absolute Galois group. -/
noncomputable def ValuationSubring.inertiaInclusion (k : Type*) [Field k]
    (A : ValuationSubring (AlgebraicClosure k)) :
    A.inertiaSubgroup k →ₜ* Field.absoluteGaloisGroup k where
  toFun σ := σ.1.1
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    change Continuous (fun σ : A.inertiaSubgroup k =>
      (σ.1.1 : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
    exact continuous_subtype_val.comp continuous_subtype_val

/-- Every class in the `n`-Selmer group of an elliptic curve over a number field is
unramified outside a finite set `S` containing the archimedean places, the places dividing `n`,
and the places of bad reduction. Equivalently, the Selmer group is contained in
`H¹(G_K, E[n]; S)`, the subgroup cut out by vanishing of restriction to inertia outside `S`.

Good reduction is expressed by the existence of a change of Weierstrass equation with good
reduction over the valuation ring of the local completion. Thus no minimality condition is
imposed on the original equation. The valuation subring `A` may be any extension of the local
valuation to its algebraic closure.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
Chapter X, Lemma X.4.3 and Corollary X.4.4. -/
theorem_wanted WeierstrassCurve.selmerGroup_unramified_outside
    (K : Type*) [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) (hn : 1 ≤ n)
    (S : Finset (NumberField.InfinitePlace K ⊕ NumberField.FinitePlace K))
    (harch : ∀ v : NumberField.InfinitePlace K, Sum.inl v ∈ S)
    (hbad : ∀ v : NumberField.FinitePlace K,
      (¬ ∃ C : WeierstrassCurve.VariableChange (v.maximalIdeal.adicCompletion K),
        (C • W.baseChange (v.maximalIdeal.adicCompletion K)).HasGoodReduction
          (v.maximalIdeal.adicCompletionIntegers K)) → Sum.inr v ∈ S)
    (hdiv : ∀ v : NumberField.FinitePlace K,
      (n : NumberField.RingOfIntegers K) ∈ v.maximalIdeal.asIdeal → Sum.inr v ∈ S) :
    ∀ c ∈ W.selmerGroup (NumberField.selmerCompletion K) n,
      ∀ v : NumberField.FinitePlace K, Sum.inr v ∉ S →
        ∀ A : ValuationSubring (AlgebraicClosure (v.maximalIdeal.adicCompletion K)),
          A.comap (algebraMap (v.maximalIdeal.adicCompletion K)
            (AlgebraicClosure (v.maximalIdeal.adicCompletion K))) =
              (Valued.v : Valuation (v.maximalIdeal.adicCompletion K) ℤᵐ⁰).valuationSubring →
          (ContinuousCohomology.map (X := W.galoisTorsion n)
            ((Field.absoluteGaloisGroup.map (algebraMap K (v.maximalIdeal.adicCompletion K))).comp
              (A.inertiaInclusion (v.maximalIdeal.adicCompletion K))) (𝟙 _) 1).hom c = 0

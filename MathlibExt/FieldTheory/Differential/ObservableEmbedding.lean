/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Differential.AlgebraicGenerators
import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Extending a matching family of observations to a differential field embedding

Equal polynomial relations define a map on the observation algebra. Full algebraic observability
lets its fraction-field embedding extend to the state field. If the observations are closed under
successive derivatives, differentiation on all algebraic state functions is then forced.
-/

@[expose] public section

namespace Differential

open MvPolynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

private theorem lift_observations {k W Ω I : Type*} [Field k] [Field W] [Field Ω]
    [Algebra k W] [Algebra k Ω] (j : I → W) (a : I → Ω)
    (hrel : ∀ p : MvPolynomial I k, aeval j p = 0 ↔ aeval a p = 0) :
    ∃ f : IntermediateField.adjoin k (Set.range j) →ₐ[k] Ω,
      ∀ i, f ⟨j i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ = a i := by
  let A := Algebra.adjoin k (Set.range j)
  let J := IntermediateField.adjoin k (Set.range j)
  let v : MvPolynomial I k →ₐ[k] A := (aeval j).codRestrict A fun p => by
    rw [show A = (aeval j).range from Algebra.adjoin_range_eq_range_aeval k j]
    exact ⟨p, rfl⟩
  have hv : Function.Surjective v := by
    rintro ⟨x, hx⟩
    rw [show A = (aeval j).range from Algebra.adjoin_range_eq_range_aeval k j] at hx
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, Subtype.ext hp⟩
  have hk : RingHom.ker v.toRingHom ≤ RingHom.ker (aeval a).toRingHom := by
    intro p hp
    exact (hrel p).mp (congrArg Subtype.val (show v p = 0 from hp))
  let g := AlgHom.liftOfSurjective v hv (aeval a) hk
  have hg (p : MvPolynomial I k) : g (v p) = aeval a p :=
    AlgHom.liftOfSurjective_apply ..
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    obtain ⟨p, rfl⟩ := hv x
    apply Subtype.ext
    exact (hrel p).mpr ((hg p).symm.trans hx)
  let f : J →ₐ[k] Ω := IsFractionRing.liftAlgHom hinj
  refine ⟨f, fun i => ?_⟩
  have hi : (⟨j i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : J) =
      algebraMap A J (v (X i)) := Subtype.ext (aeval_X j i).symm
  rw [hi]
  exact (IsFractionRing.lift_algebraMap hinj _).trans ((hg _).trans (aeval_X a i))

/-- Let `W` be a state field over a characteristic-zero field `k`, and `Ω` an algebraically
closed field over `k`. Suppose two families of observations indexed by `I` have exactly the same
polynomial relations over `k`. Suppose every element of `W` is algebraic over the field generated
by its observations. For each index `a` of a family of `k`-derivations on these fields, assume a
common successor index records the derivative of every observation on both sides. Then there is
one `k`-embedding of `W` into `Ω` matching every observation and commuting with every derivation.
In particular `Ω` can be the algebraic closure of the original state field. Existence of model
parameters giving the same IO relations is not a hypothesis this result establishes.

Sources: field-embedding argument in Ovchinnikov, Pillay, Pogudin and Scanlon, *Identifiable
specializations for ODE models*, arXiv:2308.16273v3, §III.A, step 4. The formulation in terms
of algebraicity over the observation field and a family of derivations is derived here. -/
theorem exists_embedding_of_observable_jets {k W Ω I A : Type*} [Field k] [CharZero k]
    [Field W] [Algebra k W] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (j : I → W) (y : I → Ω) (succJet : A → I → I)
    (d : A → Derivation k W W) (e : A → Derivation k Ω Ω)
    (hrel : ∀ p : MvPolynomial I k, aeval j p = 0 ↔ aeval y p = 0)
    (hobs : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range j)) W)
    (hd : ∀ a i, d a (j i) = j (succJet a i)) (he : ∀ a i, e a (y i) = y (succJet a i)) :
    ∃ f : W →ₐ[k] Ω, (∀ i, f (j i) = y i) ∧ ∀ a w, f (d a w) = e a (f w) := by
  let J := IntermediateField.adjoin k (Set.range j)
  obtain ⟨g, hg⟩ := lift_observations j y hrel
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := W) g
  have hj (i : I) : f (j i) = y i :=
    (DFunLike.congr_fun hf (⟨j i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : J)).trans (hg i)
  let : Algebra W Ω := f.toRingHom.toAlgebra
  let : IsScalarTower k W Ω := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  let : CharZero W := charZero_of_injective_algebraMap (algebraMap k W).injective
  refine ⟨f, hj, fun a w => ?_⟩
  let D := (Algebra.linearMap W Ω).compDer (d a)
  let E := (e a).compAlgebraMap W
  have hs : Set.EqOn D E (Set.range j) := by
    rintro _ ⟨i, rfl⟩
    change f (d a (j i)) = e a (f (j i))
    rw [hd, hj, hj, he]
  have hw := (hobs.isAlgebraic w).isIntegral
  exact D.eq_on_separable_over_adjoin E hs (z := w)
    (PerfectField.separable_of_irreducible (minpoly.irreducible hw))

end Differential

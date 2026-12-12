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
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Rename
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

private theorem aeval_substituted_relation {k L I T : Type*} [Field k] [Field L] [Algebra k L]
    (j : I → L) (idx : T → I) (p : MvPolynomial I k) (q : Polynomial (MvPolynomial T k)) :
    aeval j (q.eval₂ (rename idx).toRingHom p) =
      q.eval₂ (aeval (j ∘ idx)).toRingHom (aeval j p) := by
  induction q using Polynomial.induction_on' with
  | add _ _ ha hb => simp only [Polynomial.eval₂_add, map_add, ha, hb]
  | monomial n r => simp [Polynomial.eval₂_monomial, aeval_rename]

/-- Let `j` and `y` be families in field extensions `L` and `W` of `k`. Assume every polynomial
relation over `k` on `j` also holds on `y`. Suppose every polynomial expression in `j` is
algebraic over the polynomial algebra on a chosen subfamily of `j` (acting by evaluation),
and that the corresponding subfamily of `y` is algebraically independent over `k`. Then *no new*
polynomial relation appears on `y`. The families and the chosen subfamily need not be finite.

Sources: rank-preservation argument in Ovchinnikov, Pillay, Pogudin and Scanlon, *Identifiable
specializations for ODE models*, arXiv:2308.16273v3, §III.A, step 3; this relation criterion
is derived here from an annihilating polynomial with nonzero constant coefficient. -/
theorem relations_iff_of_spanning_jets {k L W I T : Type*} [Field k] [Field L] [Field W]
    [Algebra k L] [Algebra k W] (j : I → L) (y : I → W) (idx : T → I)
    (hforward : ∀ p : MvPolynomial I k, aeval j p = 0 → aeval y p = 0)
    (hspan : let _ : Algebra (MvPolynomial T k) L := (aeval (j ∘ idx)).toRingHom.toAlgebra
             ∀ p : MvPolynomial I k, IsAlgebraic (MvPolynomial T k) (aeval j p))
    (hind : AlgebraicIndependent k (y ∘ idx)) (p : MvPolynomial I k) :
    aeval j p = 0 ↔ aeval y p = 0 := by
  refine ⟨hforward p, fun hp => ?_⟩
  let : Algebra (MvPolynomial T k) L := (aeval (j ∘ idx)).toRingHom.toAlgebra
  by_contra hn
  obtain ⟨q, hq, he⟩ := (hspan p).exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hn)
  have hz := hforward _ ((aeval_substituted_relation j idx p q).trans he)
  rw [aeval_substituted_relation, hp, Polynomial.eval₂_eq_eval_map] at hz
  apply hq (hind.eq_zero_of_aeval_eq_zero _ ?_)
  simpa [Polynomial.coeff_zero_eq_eval_zero] using hz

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

namespace ObservableSpecialization

open MvPolynomial IntermediateField

/-- **State transfer at a full-rank specialization.** Let `k` be a characteristic-zero field,
`B` a commutative `k`-algebra of regular model expressions, `old` an injective evaluation in an
algebraically closed `k`-field `Ω`, and `sp` a specialization of the same expressions in a
`k`-state field `W`. Let `jet` list observations and their derivatives in `B`. In the generic
realization every polynomial in these observations must be algebraic over the polynomial algebra
on the selected `n` jets. In the specialized realization those `n` jets must be algebraically
independent, and the transcendence degree of `W/k` must be at most `n`. Finally the listed
successors must compute the given derivations on both realizations. Then exactly the same
polynomial relations over the constant field `k` hold, and a state-field embedding matches all jets
and intertwines all the derivations. Taking `Ω` to be the algebraic closure of an original state
field makes the state coordinates algebraic there. This is a criterion for a given regular
specialization, not a claim that any specialization keeps the rank. Each `k`-derivation annihilates
`k`: this is not automatically a comparison over a differential input field with `u′ ≠ 0`.

Sources: derived here from the jet-field argument of Ovchinnikov, Pillay, Pogudin and Scanlon,
*Identifiable specializations for ODE models*, arXiv:2308.16273v3, §III.A, steps 3–4, with a
transcendence-basis condition instead of the arbitrary-ranking maximum-order sum. -/
theorem state_transfer_of_full_jet_rank {k B W Ω I A : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra k B] [Field W] [Algebra k W] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (old : B →ₐ[k] Ω) (hinj : Function.Injective old) (sp : B →ₐ[k] W)
    (jet : I → B) {n : ℕ} (idx : Fin n → I) (succJet : A → I → I)
    (d : A → Derivation k W W) (e : A → Derivation k Ω Ω)
    (hspan : let _ : Algebra (MvPolynomial (Fin n) k) Ω :=
                  (aeval ((old ∘ jet) ∘ idx)).toRingHom.toAlgebra
             ∀ p : MvPolynomial I k, IsAlgebraic (MvPolynomial (Fin n) k) (aeval (old ∘ jet) p))
    (hind : AlgebraicIndependent k ((sp ∘ jet) ∘ idx)) (hdim : Algebra.trdeg k W ≤ n)
    (hd : ∀ a i, d a (sp (jet i)) = sp (jet (succJet a i)))
    (he : ∀ a i, e a (old (jet i)) = old (jet (succJet a i))) :
    (∀ p : MvPolynomial I k, aeval (old ∘ jet) p = 0 ↔ aeval (sp ∘ jet) p = 0) ∧
      ∃ f : W →ₐ[k] Ω, (∀ i, f (sp (jet i)) = old (jet i)) ∧ ∀ a w, f (d a w) = e a (f w) := by
  have forward (p : MvPolynomial I k) (hp : aeval (old ∘ jet) p = 0) : aeval (sp ∘ jet) p = 0 := by
    have h : aeval jet p = 0 :=
      hinj (((comp_aeval_apply jet old p).trans hp).trans (map_zero old).symm)
    exact (comp_aeval_apply jet sp p).symm.trans (h ▸ map_zero sp)
  have hrel := Differential.relations_iff_of_spanning_jets (old ∘ jet) (sp ∘ jet) idx
    forward hspan hind
  have hbase := hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using hdim)
  have hle : Algebra.adjoin k (Set.range ((sp ∘ jet) ∘ idx)) ≤
      (IntermediateField.adjoin k (Set.range (sp ∘ jet))).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin _ _ ⟨idx i, rfl⟩)
  have hobs : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (sp ∘ jet))) W :=
    ⟨fun w => (hbase.isAlgebraic.isAlgebraic w).tower_top_of_subalgebra_le hle⟩
  exact ⟨hrel, Differential.exists_embedding_of_observable_jets (sp ∘ jet) (old ∘ jet)
    succJet d e (fun p => (hrel p).symm) hobs hd he⟩

end ObservableSpecialization

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination

/-!
# The Galois group of an Artin–Schreier polynomial acts by translations

Let `K` have prime characteristic `p`, `a ∈ K`, and `α` a root of `X ^ p - X - a` in an extension
field. Then `K(α)/K` is Galois, and `σ ↦ σ(α) - α` is an injective group homomorphism from
`Gal(K(α)/K)` to the additive group of the prime field `𝔽_p` (the prime subfield of `K(α)`). So
the Galois group is cyclic of order dividing `p`.

The roots of `X ^ p - X - a` are the `α + c` with `c ∈ 𝔽_p`, since
`β ^ p - β - a = (β - α) ^ p - (β - α)`; they all lie in `K(α)`, so `K(α)` is a splitting field
of this separable polynomial (its derivative is `-1`). Each `σ` sends `α` to a root, so
`σ(α) - α ∈ 𝔽_p`; the map is additive because `σ` fixes `𝔽_p`, and injective because `σ` is
determined by `σ(α)`.

## Main results

* `Polynomial.artinSchreier_isGalois_and_translations`

## References

* The Stacks Project, *Fields*, §9.25, opening paragraph before Lemma 9.25.1 (Tag 09I7),
  https://stacks.math.columbia.edu/tag/09I7.
* K. Conrad, *Linear Independence of Characters*, proof of Theorem 5.13, pp. 14–15,
  https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf.
-/

@[expose] public section

open IntermediateField

namespace Polynomial

private theorem artinSchreier_isSplittingField_aux {K L : Type*} [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] (a : K) {α : L}
    (hα : α ^ p - α - algebraMap K L a = 0) :
    IsSplittingField K K⟮α⟯ (X ^ p - X - C a) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hkey : ∀ β : L, β ^ p - β - algebraMap K L a = (β - α) ^ p - (β - α) := by
    intro β
    rw [sub_pow_char]
    linear_combination hα
  have hroots : ∀ β : L, β ^ p - β - algebraMap K L a = 0 →
      ∃ c ∈ (⊥ : Subfield L), β = α + c := by
    intro β hβ
    rw [hkey, sub_eq_zero, ← Subfield.mem_bot_iff_pow_eq_self (F := L) (p := p)] at hβ
    exact ⟨β - α, hβ, by ring⟩
  have hP : (X ^ p - X - C a : K[X]) ≠ 0 := by
    rw [sub_sub]
    refine (monic_X_pow_sub ?_).ne_zero
    rw [degree_X_add_C]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hmap : (X ^ p - X - C a : K[X]).map (algebraMap K L) =
      (X ^ p - X : L[X]).comp (X - C α) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, sub_comp, pow_comp, X_comp]
    rw [sub_pow_char, ← C_pow]
    have ha : algebraMap K L a = α ^ p - α := by linear_combination -hα
    rw [ha, C_sub]
    ring
  have hsplit : ((X ^ p - X - C a : K[X]).map (algebraMap K L)).Splits := by
    rw [hmap]
    exact (splits_X_pow_char_sub_X L p).comp_X_sub_C α
  have hmem : ∀ x ∈ (X ^ p - X - C a : K[X]).rootSet L, x ∈ K⟮α⟯ := by
    intro x hx
    rw [mem_rootSet_of_ne hP] at hx
    simp only [map_sub, map_pow, aeval_X, aeval_C] at hx
    obtain ⟨c, hc, rfl⟩ := hroots x hx
    exact add_mem (mem_adjoin_simple_self K α)
      ((bot_le : (⊥ : Subfield L) ≤ (K⟮α⟯).toSubfield) hc)
  rw [IntermediateField.isSplittingField_iff]
  refine ⟨splits_of_splits hsplit hmem, le_antisymm ?_ ?_⟩
  · rw [adjoin_simple_le_iff]
    refine subset_adjoin K _ ?_
    rw [mem_rootSet_of_ne hP]
    simpa using hα
  · rw [adjoin_le_iff]
    exact hmem

/-- **The Galois group of an Artin–Schreier polynomial acts by translations.** Let `K` be a field
of prime characteristic `p`, `a ∈ K`, and `α` a root of `X ^ p - X - a` in a field extension `E`
of `K`; write `α` also for its copy `AdjoinSimple.gen K α` in `L = K(α)`. Then `L/K` is Galois,
there is an injective group homomorphism `f` from `Gal(L/K)` to the additive group of the prime
field `𝔽_p` of `L` with `f(σ) = σ(α) - α`, and `Gal(L/K)` is cyclic of order dividing `p`.
This includes the case `α ∈ K`, where the group is trivial.

Source: The Stacks Project, *Fields*, §9.25, opening paragraph before Lemma 9.25.1 (Tag 09I7),
https://stacks.math.columbia.edu/tag/09I7; K. Conrad, *Linear Independence of Characters*, proof
of Theorem 5.13, pp. 14–15, https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf, for
the translation action. -/
theorem artinSchreier_isGalois_and_translations {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (a : K) {α : E}
    (hα : α ^ p - α - algebraMap K E a = 0) :
    IsGalois K K⟮α⟯ ∧
      ∃ f : (K⟮α⟯ ≃ₐ[K] K⟮α⟯) →* Multiplicative (⊥ : Subfield K⟮α⟯),
        Function.Injective f ∧
        (∀ σ, ((Multiplicative.toAdd (f σ) : (⊥ : Subfield K⟮α⟯)) : K⟮α⟯) =
          σ (AdjoinSimple.gen K α) - AdjoinSimple.gen K α) ∧
        IsCyclic (K⟮α⟯ ≃ₐ[K] K⟮α⟯) ∧ Nat.card (K⟮α⟯ ≃ₐ[K] K⟮α⟯) ∣ p := by
  set L := K⟮α⟯
  set γ := AdjoinSimple.gen K α
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hγ : γ ^ p - γ - algebraMap K L a = 0 := by
    apply (algebraMap L E).injective
    rw [map_zero, map_sub, map_sub, map_pow, AdjoinSimple.algebraMap_gen,
      ← IsScalarTower.algebraMap_apply]
    exact hα
  -- `L/K` is Galois
  have hsplit := artinSchreier_isSplittingField_aux p a hα
  have hsep : (X ^ p - X - C a : K[X]).Separable := by
    rw [separable_def]
    have hder : derivative (X ^ p - X - C a : K[X]) = -1 := by
      simp [derivative_X_pow]
    rw [hder]
    exact isCoprime_one_right.neg_right
  have hGal : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  -- the translation map
  have hmemb : ∀ σ : L ≃ₐ[K] L, σ γ - γ ∈ (⊥ : Subfield L) := by
    intro σ
    rw [Subfield.mem_bot_iff_pow_eq_self (F := L) (p := p)]
    have h1 : (σ γ) ^ p - σ γ - algebraMap K L a = 0 := by
      have := congrArg σ hγ
      rwa [map_sub, map_sub, map_pow, AlgEquiv.commutes, map_zero] at this
    rw [sub_pow_char]
    linear_combination h1 - hγ
  have hfix : ∀ (σ : L ≃ₐ[K] L) (c : L), c ∈ (⊥ : Subfield L) → σ c = c := by
    intro σ c hc
    have hle : (⊥ : Subfield L) ≤ RingHom.eqLocusField (σ : L →+* L) (RingHom.id L) := bot_le
    exact hle hc
  let f : (L ≃ₐ[K] L) →* Multiplicative (⊥ : Subfield L) :=
    { toFun := fun σ => Multiplicative.ofAdd ⟨σ γ - γ, hmemb σ⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext
        simp
      map_mul' := fun σ τ => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        simp only [toAdd_ofAdd, AlgEquiv.mul_apply, toAdd_mul, Subfield.coe_add]
        have h := hfix σ (τ γ - γ) (hmemb τ)
        rw [map_sub] at h
        linear_combination h }
  have hinj : Function.Injective f := by
    intro σ τ hστ
    have h : σ γ = τ γ := by
      have := congrArg (fun x => ((Multiplicative.toAdd x : (⊥ : Subfield L)) : L)) hστ
      simpa [f] using this
    apply AlgEquiv.coe_toAlgHom_injective
    apply adjoin_algHom_ext
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  have hcard : Nat.card (Multiplicative (⊥ : Subfield L)) = p := Subfield.card_bot L p
  have : IsCyclic (Multiplicative (⊥ : Subfield L)) := isCyclic_of_prime_card hcard
  refine ⟨hGal, f, hinj, fun σ => rfl, isCyclic_of_injective f hinj, ?_⟩
  rw [← hcard, Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
  exact Subgroup.card_subgroup_dvd_card _

end Polynomial

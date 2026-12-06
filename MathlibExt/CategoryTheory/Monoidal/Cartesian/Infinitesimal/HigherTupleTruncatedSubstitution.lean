/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleTruncatedEvaluation
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Pointed polynomial endomorphisms of total-degree quotients

Substitution by polynomials with zero constant coefficients preserves the variable ideal,
and hence each power of that ideal. Evaluating a residue on a substituted infinitesimal
tuple is therefore the same as applying the induced algebra endomorphism to the residue
and evaluating on the original tuple.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {A σ : Type*} [CommRing A]

local notation "J" => idealOfVars σ A
local notation "Q[" k "]" => MvPolynomial σ A ⧸ J ^ (k + 1)
local notation "mk[" k "]" => Ideal.Quotient.mkₐ A (J ^ (k + 1))

private theorem idealOfVars_le_comap_bind₁ (p : σ → MvPolynomial σ A)
    (hp : ∀ i, constantCoeff (p i) = 0) : J ≤ Ideal.comap (bind₁ p) J := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  change bind₁ p (X i) ∈ J
  rw [bind₁_X_right, ← pow_one J, mem_pow_idealOfVars_iff']
  intro d hd
  rw [(Finsupp.degree_eq_zero_iff d).1 (Nat.le_zero.mp (Nat.le_of_lt_succ hd))]
  exact hp i

/-- Pointed substitution induces an algebra endomorphism of the quotient by the
`(k+1)`-st power of the variable ideal. -/
@[no_expose]
def truncatedBind (k : ℕ) (p : σ → MvPolynomial σ A)
    (hp : ∀ i, constantCoeff (p i) = 0) : Q[k] →ₐ[A] Q[k] :=
  Ideal.quotientMapₐ _ (bind₁ p)
    ((Ideal.pow_right_mono (idealOfVars_le_comap_bind₁ p hp) (k + 1)).trans
      (Ideal.le_comap_pow (K := J) (bind₁ p) (k + 1)))

/-- On the quotient map from the entire polynomial algebra, the descended endomorphism agrees
with ordinary `bind₁` followed by taking the residue. -/
theorem truncatedBind_comp_mk (k : ℕ) (p : σ → MvPolynomial σ A)
    (hp : ∀ i, constantCoeff (p i) = 0) :
    (truncatedBind k p hp).comp mk[k] = mk[k].comp (bind₁ p) :=
  Ideal.quotient_map_comp_mkₐ _ _ _

private theorem truncatedBind_mk (k : ℕ) (p : σ → MvPolynomial σ A)
    (hp : ∀ i, constantCoeff (p i) = 0) (q : MvPolynomial σ A) :
    truncatedBind k p hp (mk[k] q) = mk[k] (bind₁ p q) :=
  AlgHom.congr_fun (truncatedBind_comp_mk k p hp) q

/-- Substitution by the variables themselves induces the identity on the quotient. -/
theorem truncatedBind_X (k : ℕ) :
    truncatedBind k (X : σ → MvPolynomial σ A) (fun _ ↦ by simp) = AlgHom.id A Q[k] := by
  apply Ideal.Quotient.algHom_ext A
  rw [truncatedBind_comp_mk, bind₁_X_left, AlgHom.comp_id, AlgHom.id_comp]

private theorem comp_pointed (p : σ → MvPolynomial σ A) (hp : ∀ i, constantCoeff (p i) = 0)
    (q : σ → MvPolynomial σ A) (hq : ∀ i, constantCoeff (q i) = 0) (i : σ) :
    constantCoeff (bind₁ p (q i)) = 0 := by
  let atZero : MvPolynomial σ A →ₐ[A] A := aeval (0 : σ → A)
  have h : atZero.comp (bind₁ p) = atZero := by
    apply algHom_ext
    intro j
    simp [atZero, hp j]
  simpa [atZero, hq i] using AlgHom.congr_fun h (q i)

/-- The composite of two descended endomorphisms is the descent for the pointed family
obtained by substituting the first family's expressions into the second family's expressions. -/
theorem truncatedBind_comp (k : ℕ) (p q : σ → MvPolynomial σ A)
    (hp : ∀ i, constantCoeff (p i) = 0) (hq : ∀ i, constantCoeff (q i) = 0) :
    ∃ h : ∀ i, constantCoeff (bind₁ p (q i)) = 0,
      (truncatedBind k p hp).comp (truncatedBind k q hq) =
        truncatedBind k (fun i ↦ bind₁ p (q i)) h := by
  refine ⟨comp_pointed p hp q hq, ?_⟩
  apply Ideal.Quotient.algHom_ext A
  ext1 r
  simp only [AlgHom.comp_apply, truncatedBind_mk, bind₁_bind₁]

end MvPolynomial

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {n : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasEqualizer (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))]

/-- Evaluation on the tuple obtained by pointed substitution equals evaluation on the original
order-`k` tuple precomposed with the descended endomorphism of total-degree residues. -/
theorem truncatedEvaluation_comp_truncatedBind {T : C}
    (p : Fin n → MvPolynomial (Fin n) (T ⟶ R)) (hp : ∀ i, MvPolynomial.constantCoeff (p i) = 0)
    (x : T ⟶ higherInfinitesimalsTuple R k n) :
    (truncatedEvaluation R k x).comp (MvPolynomial.truncatedBind k p hp) =
      truncatedEvaluation R k (pointedPolynomialSubstitution R k p hp x) := by
  apply Ideal.Quotient.algHom_ext (T ⟶ R)
  ext1 q
  simp only [AlgHom.comp_apply, MvPolynomial.truncatedBind_mk, truncatedEvaluation_mk,
    MvPolynomial.aeval_bind₁, pointedPolynomialSubstitution_coord]

end CategoryTheory.higherInfinitesimalsTuple

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.CoefficientMaps
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original polynomial Koszul filtration quotients and coefficient maps

The coordinate filtration in exterior degree `n` has polynomial support degree at most `p-n`.
Multiplication by one variable increases polynomial degree by at most one, while the Koszul
differential decreases exterior degree by one. The original differential therefore preserves
this filtration, without finiteness of the variable family or a nontrivial coefficient ring.

Native submodule quotient maps give the actual quotient differential and coefficient maps.
Their original quotient projections, differential square and coefficient composition are
proved on representatives. No exactness of coefficient change is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace KoszulComplex

universe u v w t

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S]
variable {T : Type t} [CommRing T] {I : Type v}

local notation:max "C" A:max n:max => Set.powersetCard I n →₀ MvPolynomial I A
local notation:max "F" A:max n:max p:max => polynomialCoefficientFiltration (I := I) A n p

private theorem polynomial_mem_restrictTotalDegree_iff (d : ℕ) (a : MvPolynomial I R) :
    a ∈ MvPolynomial.restrictTotalDegree I R d ↔ a.totalDegree ≤ d := by
  classical
  rw [MvPolynomial.restrictTotalDegree, MvPolynomial.mem_restrictSupport_iff]
  change (∀ e ∈ a.support, (e.sum fun _ k => k) ≤ d) ↔ a.totalDegree ≤ d
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]

private theorem polynomial_mul_X_mem_restrictTotalDegree (d : ℕ) (a : MvPolynomial I R)
    (ha : a ∈ MvPolynomial.restrictTotalDegree I R d) (i : I) :
    a * MvPolynomial.X i ∈ MvPolynomial.restrictTotalDegree I R (d + 1) := by
  have hX : (MvPolynomial.X i : MvPolynomial I R).totalDegree ≤ 1 := by
    simpa [MvPolynomial.X] using
      MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)
  apply (polynomial_mem_restrictTotalDegree_iff _ _).mpr
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((polynomial_mem_restrictTotalDegree_iff _ _).mp ha) hX)

/-- Native semilinear quotient map induced by the original coefficient-ring map. -/
def polynomialCoefficientQuotientMap (f : R →+* S) (n p : ℕ) :
    (C R n ⧸ F R n p) →ₛₗ[f] (C S n ⧸ F S n p) :=
  (F R n p).mapQ (F S n p) (polynomialCoefficientBaseLinearMap f n) (by
    intro c hc
    exact polynomialCoefficientBaseMap_mem_filtration f n p c hc)

/-- The quotient map reads the actual mapped representative through the native projection. -/
@[simp]
theorem polynomialCoefficientQuotientMap_mk (f : R →+* S) (n p : ℕ) (c : C R n) :
    polynomialCoefficientQuotientMap f n p ((F R n p).mkQ c) =
      (F S n p).mkQ (polynomialCoefficientBaseMap f n c) := rfl

/-- Original quotient projections commute with the actual coefficient map. -/
theorem polynomialCoefficientQuotientMap_mkQ (f : R →+* S) (n p : ℕ) :
    (polynomialCoefficientQuotientMap (I := I) f n p).comp (F R n p).mkQ =
      (F S n p).mkQ.comp (polynomialCoefficientBaseLinearMap f n) := by
  ext c
  rfl

/-- The coefficient identity is the identity on the actual quotient. -/
theorem polynomialCoefficientQuotientMap_id (n p : ℕ) :
    polynomialCoefficientQuotientMap (I := I) (RingHom.id R) n p = LinearMap.id := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on (F R n p) q ?_
  intro c
  rw [polynomialCoefficientQuotientMap_mk, polynomialCoefficientBaseMap_id]
  rfl

/-- Native quotient maps retain source-first coefficient composition. -/
theorem polynomialCoefficientQuotientMap_comp (f : R →+* S) (g : S →+* T) (n p : ℕ) :
    (letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩;
      (polynomialCoefficientQuotientMap (I := I) g n p).comp
        (polynomialCoefficientQuotientMap (I := I) f n p)) =
      polynomialCoefficientQuotientMap (I := I) (g.comp f) n p := by
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on (F R n p) q ?_
  intro c
  simp only [LinearMap.comp_apply, polynomialCoefficientQuotientMap_mk]
  exact congrArg (F T n p).mkQ
    (congrArg (fun h => h c) (polynomialCoefficientBaseMap_comp f g n))

section Differential

variable [LinearOrder I]

/-- The original signed coordinate differential preserves the total coefficient filtration. -/
theorem polynomialCoefficientDifferential_mem_filtration (n p : ℕ) (c : C R (n + 1))
    (hc : c ∈ F R (n + 1) p) : polynomialCoefficientDifferential R n c ∈ F R n p := by
  classical
  by_cases h : n + 1 ≤ p
  · have hn : n ≤ p := by omega
    have hdegree : p - (n + 1) + 1 = p - n := by omega
    have hc' := (polynomialCoefficientFiltration_mem_iff R (n + 1) p h c).mp hc
    have hterm (s : Set.powersetCard I (n + 1)) :
        polynomialCoefficientDifferential R n (Finsupp.single s (c s)) ∈ F R n p := by
      rw [polynomialCoefficientDifferential_single]
      apply (F R n p).sum_mem
      intro i hi
      apply (F R n p).smul_mem
      apply polynomialCoefficientFiltration_single R n p hn
      simpa only [hdegree] using polynomial_mul_X_mem_restrictTotalDegree
        (p - (n + 1)) (c s) (hc' s) (Set.powersetCard.ofFinEmbEquiv.symm s i)
    have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
      exact (Finsupp.sum_single c).symm
    rw [hsum, map_sum]
    exact (F R n p).sum_mem fun s hs => hterm s
  · have hp : p < n + 1 := Nat.lt_of_not_ge h
    rw [polynomialCoefficientFiltration_eq_bot_of_lt R (n + 1) p hp] at hc
    have hz : c = 0 := by simpa using hc
    subst c
    simpa only [map_zero] using (F R n p).zero_mem

/-- The actual coordinate differentials square to zero through the original exterior chart. -/
theorem polynomialCoefficientDifferential_comp (n : ℕ) :
    (polynomialCoefficientDifferential (I := I) R n).comp
        (polynomialCoefficientDifferential R (n + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  obtain ⟨z, rfl⟩ := (polynomialExteriorBasis R (n + 2)).repr.surjective c
  change polynomialCoefficientDifferential R n
      (polynomialCoefficientDifferential R (n + 1)
        ((polynomialExteriorBasis R (n + 2)).repr z)) = 0
  rw [polynomialCoefficientDifferential_repr, polynomialCoefficientDifferential_repr]
  have hz := LinearMap.congr_fun (differential_comp_differential
    (MvPolynomial I R) (I →₀ MvPolynomial I R)
    (finsuppFunctional (MvPolynomial I R) MvPolynomial.X) n) z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz
  rw [hz, map_zero]

/-- The original differential descends to the actual native filtration quotient. -/
def polynomialCoefficientQuotientDifferential (n p : ℕ) :
    (C R (n + 1) ⧸ F R (n + 1) p) →ₗ[R] (C R n ⧸ F R n p) :=
  (F R (n + 1) p).mapQ (F R n p) (polynomialCoefficientDifferential R n) (by
    intro c hc
    exact polynomialCoefficientDifferential_mem_filtration n p c hc)

/-- The quotient differential reads the actual signed differential of its representative. -/
@[simp]
theorem polynomialCoefficientQuotientDifferential_mk (n p : ℕ) (c : C R (n + 1)) :
    polynomialCoefficientQuotientDifferential n p ((F R (n + 1) p).mkQ c) =
      (F R n p).mkQ (polynomialCoefficientDifferential R n c) := rfl

/-- Actual coefficient change commutes with the native quotient differential. -/
theorem polynomialCoefficientQuotientMap_differential (f : R →+* S) (n p : ℕ) :
    (polynomialCoefficientQuotientMap (I := I) f n p).comp
        (polynomialCoefficientQuotientDifferential (R := R) n p) =
      (polynomialCoefficientQuotientDifferential (R := S) n p).comp
        (polynomialCoefficientQuotientMap f (n + 1) p) := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on (F R (n + 1) p) q ?_
  intro c
  simp only [LinearMap.comp_apply, polynomialCoefficientQuotientMap_mk,
    polynomialCoefficientQuotientDifferential_mk]
  exact congrArg (F S n p).mkQ (polynomialCoefficientBaseMap_differential f n c)

/-- The native quotient differentials also square to zero. -/
theorem polynomialCoefficientQuotientDifferential_comp (n p : ℕ) :
    (polynomialCoefficientQuotientDifferential (R := R) (I := I) n p).comp
        (polynomialCoefficientQuotientDifferential (n + 1) p) = 0 := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on (F R (n + 2) p) q ?_
  intro c
  simp only [LinearMap.comp_apply, polynomialCoefficientQuotientDifferential_mk,
    LinearMap.zero_apply]
  have hc := LinearMap.congr_fun (polynomialCoefficientDifferential_comp (R := R) (I := I) n) c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hc
  rw [hc, map_zero]

/-- The actual quotient complex has native filtration quotients as terms and the descended D. -/
def polynomialCoefficientQuotientComplex (p : ℕ) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of R (C R n ⧸ F R n p))
    (fun n => ModuleCat.ofHom (polynomialCoefficientQuotientDifferential n p))
    (fun n => by
      rw [← ModuleCat.ofHom_comp, polynomialCoefficientQuotientDifferential_comp,
        ModuleCat.ofHom_zero])

/-- The quotient complex retains its actual native quotient term. -/
theorem polynomialCoefficientQuotientComplex_X (p n : ℕ) :
    (polynomialCoefficientQuotientComplex (R := R) (I := I) p).X n =
      ModuleCat.of R (C R n ⧸ F R n p) := rfl

/-- The quotient complex retains the literal descended signed differential. -/
theorem polynomialCoefficientQuotientComplex_d_succ (p n : ℕ) :
    (polynomialCoefficientQuotientComplex (R := R) (I := I) p).d (n + 1) n =
      ModuleCat.ofHom (polynomialCoefficientQuotientDifferential n p) := by
  simp only [polynomialCoefficientQuotientComplex, ChainComplex.of_d]

end Differential

/-- Native underlying quotient module endomorphisms retain coefficient composition. -/
theorem polynomialCoefficientQuotientMap_intLinear_mul (f g : R →+* R) (n p : ℕ) :
    (polynomialCoefficientQuotientMap (I := I) (f.comp g) n p).toAddMonoidHom.toIntLinearMap =
      (polynomialCoefficientQuotientMap f n p).toAddMonoidHom.toIntLinearMap *
        (polynomialCoefficientQuotientMap g n p).toAddMonoidHom.toIntLinearMap := by
  apply LinearMap.ext
  intro q
  exact (LinearMap.congr_fun
    (polynomialCoefficientQuotientMap_comp (I := I) g f n p) q).symm

end KoszulComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic

/-!
# The normalization and conductor of the cuspidal polynomial order

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 3-4 and its solution.
-/
namespace Polynomial
open Algebra
variable (k : Type*) [Field k]
private noncomputable abbrev A :=
  Algebra.adjoin k ({X ^ 2, X ^ 3} : Set k[X])

private lemma mulCoeff (f g : k[X]) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, Finset.sum_insert]

private lemma coeffTest (p : k[X]) : p ∈ A k ↔ p.coeff 1 = 0 := by
  classical
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with rfl | h
      · simp [coeff_X_pow]
      · obtain rfl := Set.mem_singleton_iff.mp h; simp [coeff_X_pow]
    | algebraMap c => simp [algebraMap_eq]
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy => simp [mulCoeff, hx, hy]
  · intro h
    have x2 : X ^ 2 ∈ A k := Algebra.subset_adjoin (by simp)
    have x3 : X ^ 3 ∈ A k := Algebra.subset_adjoin (by simp)
    have powers (n : ℕ) : n ≠ 1 → (X : k[X]) ^ n ∈ A k := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro one
        rcases n with _ | n
        · simp
        rcases n with _ | n
        · contradiction
        cases n with
        | zero => exact x2
        | succ n =>
          by_cases z : n = 0
          · subst n; exact x3
          · rw [show n + 1 + 1 + 1 = (n + 1) + 2 by omega, pow_add]
            exact (A k).mul_mem (ih _ (by omega) (by omega)) x2
    rw [p.as_sum_support_C_mul_X_pow]; apply Subalgebra.sum_mem; intro i hi
    apply (A k).mul_mem ((A k).algebraMap_mem _); apply powers; rintro rfl
    exact (mem_support_iff.mp hi) h

private lemma timesX2 (p : k[X]) : p * X ^ 2 ∈ A k :=
  (coeffTest ..).mpr
    (by rw [show p * X ^ 2 = (p * X) * X by ring, coeff_mul_X, coeff_mul_X_zero])

private lemma integ : Algebra.IsIntegral (A k) k[X] :=
  ⟨by
    intro p
    let w : A k := ⟨X ^ 2, timesX2 k 1 |> fun e => by simpa using e⟩
    have mem : IsIntegral (A k) (X : k[X]) :=
      ⟨X ^ 2 - C w, monic_X_pow_sub_C _ (by decide), by simp [w]⟩
    induction p using Polynomial.induction_on' with
    | add a b ha hb => exact ha.add hb
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      exact
        (isIntegral_algebraMap (x := (⟨C a, (A k).algebraMap_mem a⟩ : A k))).mul
          (mem.pow n)⟩

private lemma frac : IsFractionRing (A k) (RatFunc k) := by
  apply IsFractionRing.of_field
  intro z; obtain ⟨p, q, h, e⟩ := IsFractionRing.div_surjective k[X] z
  use ⟨p * X ^ 2, timesX2 k p⟩, ⟨q * X ^ 2, timesX2 k q⟩; rw [← e]
  change
    _ =
      (algebraMap k[X] (RatFunc k)) (p * X ^ 2) /
        (algebraMap k[X] (RatFunc k)) (q * X ^ 2)
  rw [map_mul, map_mul, mul_div_mul_right]
  exact
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr
      (pow_ne_zero _ X_ne_zero)

private lemma maxPrime (I : Ideal (A k)) (hi : I.IsPrime) (hn : I ≠ ⊥) : I.IsMaximal := by
  let it := integ k; let := hi
  have btm : (⊥ : Ideal k[X]).under (A k) = ⊥ := by
    ext v; change v.val = 0 ↔ v = 0
    exact ⟨fun h => Subtype.ext h, fun e => congrArg Subtype.val e⟩
  obtain ⟨Q, _, hq, eq⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal k[X])
      (by rw [btm]; exact bot_le)
  have qn : Q ≠ ⊥ := by rintro rfl; exact hn (eq.symm.trans btm)
  let qmax : Q.IsMaximal := hq.isMaximal qn
  exact eq ▸ Ideal.IsMaximal.under (A k) Q

/-- **The cuspidal order normalizes to the polynomial ring and has conductor (t²).**
All its nonzero prime ideals are maximal, but t is integral and missing from the order.

Source: posed as an exercise in J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Exercise 3-4, p. 67, with Milne's solution on p. 155. The exact conductor, coefficient criterion and normalization description are derived here.
-/
public theorem cuspidal_order_normalization_and_conductor :
    let R := Algebra.adjoin k ({X ^ 2, X ^ 3} : Set k[X])
    IsNoetherianRing R ∧
      (∀ I : Ideal R, I.IsPrime → I ≠ ⊥ → I.IsMaximal) ∧
        IsFractionRing R (RatFunc k) ∧
          IsIntegralClosure k[X] R (RatFunc k) ∧
            ¬IsIntegrallyClosed R ∧
              ¬IsDedekindDomain R ∧
                (∀ p : k[X], p ∈ R ↔ p.coeff 1 = 0) ∧
                  ∀ p : k[X], (∀ q : k[X], p * q ∈ R) ↔ p ∈ Ideal.span {X ^ 2} := by
  classical
  intro R; let f := frac k; let it := integ k
  have closed := IsIntegralClosure.of_isIntegrallyClosed k[X] R (RatFunc k)
  have xn : (X : k[X]) ∉ R := by rw [coeffTest]; simp
  have no : ¬IsIntegrallyClosed R := by
    intro cl; let := cl
    have hx := (it.1 (X : k[X])).map (IsScalarTower.toAlgHom R k[X] (RatFunc k))
    obtain ⟨v, e⟩ := (isIntegrallyClosed_iff (RatFunc k)).mp cl hx
    apply xn; have eq : v.val = X := (IsFractionRing.injective k[X] (RatFunc k)) e
    exact eq ▸ v.property
  let ft : Algebra.FiniteType k (A k) :=
    Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
  have noeth : IsNoetherianRing (A k) :=
    isNoetherianRing_of_fg ⟨{X ^ 2, X ^ 3}, by simp [A]⟩
  refine
    ⟨noeth, maxPrime k, f, closed, no, fun h => no (by let := h; infer_instance),
      coeffTest k, ?_⟩
  intro p; rw [Ideal.mem_span_singleton, X_pow_dvd_iff]; constructor
  · intro H d hd; have h0 := (coeffTest k _).mp (H X)
    have h1 := (coeffTest k _).mp (H 1); rw [coeff_mul_X] at h0; rw [mul_one] at h1
    interval_cases d <;> assumption
  · intro h q; rw [coeffTest, mulCoeff, h 0 (by decide), h 1 (by decide)]; ring


end Polynomial

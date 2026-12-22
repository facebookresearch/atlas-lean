/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial power roots of invertible operators

An `m`th root inside `K[T]` is more restrictive than an arbitrary operator root. First solve
the power equation in each residue field of the minimal polynomial. Simplicity of these roots
allows lifting through the repeated irreducible factors, and the Chinese remainder theorem
combines the lifts into a single polynomial in the original operator.
-/

namespace Polynomial

/-- Let `q` be irreducible with `q ∤ X`, and let `m` be nonzero in the coefficient field.
If some polynomial is an `m`th root of `X` modulo `q`, then for each `k` some polynomial
is an `m`th root of `X` modulo `q ^ k`. -/
private theorem exists_pow_dvd_pow_sub_X {K : Type*} [Field K] (m : ℕ) (hm : (m : K) ≠ 0)
    (q : K[X]) (hq : Irreducible q) (hx : ¬ q ∣ X)
    (hroot : ∃ a : K[X], q ∣ a ^ m - X) (k : ℕ) :
    ∃ b : K[X], q ^ k ∣ b ^ m - X := by
  classical
  cases k with
  | zero => exact ⟨0, by simp⟩
  | succ n =>
    induction n with
    | zero => simpa using hroot
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      have hm' : m ≠ 0 := fun e ↦ hm (by simp [e])
      have hqa : ¬ q ∣ a := by
        intro h
        have h₁ := h.trans (dvd_pow_self a hm')
        have h₂ := (dvd_pow_self q (Nat.succ_ne_zero n)).trans ha
        exact hx (by simpa using dvd_sub h₁ h₂)
      let D : K[X] := (m : K[X]) * a ^ (m - 1)
      have hqm : IsCoprime q (m : K[X]) := by
        refine ⟨0, C (m : K)⁻¹, ?_⟩
        rw [zero_mul, zero_add, ← C_eq_natCast, ← C_mul, inv_mul_cancel₀ hm, map_one]
      obtain ⟨v, u, hbez⟩ : IsCoprime q D :=
        hqm.mul_right (hq.coprime_iff_not_dvd.mpr hqa).pow_right
      obtain ⟨g, hg⟩ := ha
      let h : K[X] := -(q ^ (n + 1) * u * g)
      obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add
        ((X : Polynomial K[X]) ^ m) a h
      have ht : c * h ^ 2 + D * h + a ^ m = (a + h) ^ m := by
        simpa only [derivative_X_pow, eval_C_mul, eval_pow, eval_X, D] using hc
      refine ⟨a + h, c * q ^ n * (u * g) ^ 2 + v * g, ?_⟩
      calc
        (a + h) ^ m - X = c * h ^ 2 + D * h + (a ^ m - X) := by rw [← ht]; ring
        _ = q ^ (n + 1 + 1) * (c * q ^ n * (u * g) ^ 2 + v * g) := by
          rw [hg]
          dsimp only [h]
          simp only [pow_succ q]
          linear_combination -(q ^ n * q * g) * hbez

/-- For monic `f`, an `m`th root of `X` modulo every power of each irreducible factor
of `f` gives an `m`th root of `X` modulo `f`. -/
private theorem exists_dvd_pow_sub_X_of_forall_irreducible_pow {K : Type*} [Field K]
    {f : K[X]} (hf : f.Monic) (m : ℕ)
    (h : ∀ q : K[X], Irreducible q → q ∣ f → ∀ k : ℕ, ∃ y : K[X], q ^ k ∣ y ^ m - X) :
    ∃ p : K[X], f ∣ p ^ m - X := by
  suffices aux : ∀ d : K[X], d ∣ f → ∃ p : K[X], d ∣ p ^ m - X from aux f dvd_rfl
  intro d
  induction d using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact fun hd => (hf.ne_zero (zero_dvd_iff.mp hd)).elim
  | h1 hu => exact fun _ => ⟨0, hu.dvd⟩
  | hpr k hq =>
    cases k with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ k =>
      intro hd
      exact h _ hq.irreducible ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans hd) (k + 1)
  | @hcp a b hab iha ihb =>
    intro hd
    obtain ⟨u, hu⟩ := iha ((dvd_mul_right a b).trans hd)
    obtain ⟨v, hv⟩ := ihb ((dvd_mul_left b a).trans hd)
    obtain ⟨s, t, hst⟩ := hab.isCoprime
    let p := s * a * v + t * b * u
    have ha : a ∣ p - u := by
      refine ⟨s * (v - u), ?_⟩
      dsimp [p]
      linear_combination u * hst
    have hb : b ∣ p - v := by
      refine ⟨t * (u - v), ?_⟩
      dsimp [p]
      linear_combination v * hst
    refine ⟨p, hab.isCoprime.mul_dvd ?_ ?_⟩
    · simpa only [sub_add_sub_cancel] using dvd_add (ha.trans (sub_dvd_pow_sub_pow p u m)) hu
    · simpa only [sub_add_sub_cancel] using dvd_add (hb.trans (sub_dvd_pow_sub_pow p v m)) hv

private theorem quotient_pow_root_iff {K : Type*} [Field K] (q : K[X]) (m : ℕ) :
    (∃ x : K[X] ⧸ Ideal.span ({q} : Set K[X]), x ^ m = Ideal.Quotient.mk _ X) ↔
      ∃ p : K[X], q ∣ p ^ m - X := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨p, by rwa [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hx⟩
  · rintro ⟨p, hp⟩
    exact ⟨Ideal.Quotient.mk _ p, by rwa [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]⟩

end Polynomial

open Polynomial Module

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem not_dvd_X_of_irreducible_factor (T : End K V) (hT : IsUnit T)
    (q : K[X]) (hq : Irreducible q) (hd : q ∣ minpoly K T) : ¬ q ∣ X := by
  intro hx
  have hlin : (X : K[X]) ∣ minpoly K T :=
    ((hq.associated_of_dvd irreducible_X hx).symm.dvd).trans hd
  have hroot : (minpoly K T).IsRoot 0 := dvd_iff_isRoot.mp (by simpa using hlin)
  have he := hasEigenvalue_iff_isRoot.mpr hroot
  exact he ((T.eigenspace_zero).trans (T.isUnit_iff_ker_eq_bot.mp hT))

/-- **Polynomial power roots of an invertible operator: the residue-field criterion.**
Let $T$ be an invertible endomorphism of a finite-dimensional vector space over a field $K$,
and let $m$ be a positive integer whose image in $K$ is nonzero. There is a polynomial $p$ over
$K$ with $p(T)^m=T$ if and only if, for every irreducible divisor $q$ of the minimal polynomial
of $T$, the residue class of $X$ in $K[X]/(q)$ is an $m$th power in that field. No splitting
assumption is made. The root on the operator side must belong to $K[T]$.

Source: The Stacks Project, [§15.11, Lemma 15.11.2](https://stacks.math.columbia.edu/tag/09XD)
and [§10.153, Definition 10.153.1](https://stacks.math.columbia.edu/tag/04GE), for the henselian
property at a nilpotent ideal and simple-root lifting in a henselian local ring. The criterion
for roots that are polynomials in the operator is derived here, not stated in those references. -/
public theorem exists_aeval_pow_eq_iff_residue_roots (T : End K V) (hT : IsUnit T) (m : ℕ)
    (hm : (m : K) ≠ 0) :
    (∃ p : K[X], (aeval T p) ^ m = T) ↔ ∀ q : K[X], Irreducible q → q ∣ minpoly K T →
      ∃ x : K[X] ⧸ Ideal.span ({q} : Set K[X]), x ^ m = Ideal.Quotient.mk _ X := by
  simp_rw [Polynomial.quotient_pow_root_iff]
  constructor
  · rintro ⟨p, hp⟩ q _ hq
    have hd : minpoly K T ∣ p ^ m - X := minpoly.dvd_iff.mpr (by simp [hp])
    exact ⟨p, hq.trans hd⟩
  · intro h
    obtain ⟨p, hp⟩ := Polynomial.exists_dvd_pow_sub_X_of_forall_irreducible_pow
      (minpoly.monic (LinearMap.isIntegral T)) m (fun q hq hd =>
        Polynomial.exists_pow_dvd_pow_sub_X m hm q hq (not_dvd_X_of_irreducible_factor T hT q hq hd)
          (h q hq hd))
    exact ⟨p, by simpa [sub_eq_zero] using minpoly.dvd_iff.mp hp⟩

/-- For a split minimal polynomial, solving the power congruence at every irreducible
factor is equivalent to extracting an `m`th root of every eigenvalue in the base field. -/
private theorem forall_dvd_pow_sub_X_iff_eigenvalues (T : End K V) (m : ℕ)
    (hs : (minpoly K T).Splits) :
    (∀ q : K[X], Irreducible q → q ∣ minpoly K T → ∃ p : K[X], q ∣ p ^ m - X) ↔
      ∀ a : K, T.HasEigenvalue a → ∃ b : K, b ^ m = a := by
  constructor
  · intro h a ha
    obtain ⟨p, hp⟩ := h (X - C a) (irreducible_X_sub_C a)
      (dvd_iff_isRoot.mpr (hasEigenvalue_iff_isRoot.mp ha))
    exact ⟨p.eval a, by simpa [IsRoot.def, sub_eq_zero] using dvd_iff_isRoot.mp hp⟩
  · intro h q hq hdiv
    have hs' := hs.of_dvd (minpoly.ne_zero (LinearMap.isIntegral T)) hdiv
    obtain ⟨a, ha⟩ := hs'.exists_eval_eq_zero (degree_pos_of_irreducible hq).ne'
    have hlin : X - C a ∣ q := dvd_iff_isRoot.mpr ha
    obtain ⟨b, hb⟩ := h a (hasEigenvalue_iff_isRoot.mpr (dvd_iff_isRoot.mp (hlin.trans hdiv)))
    have hassoc := (irreducible_X_sub_C a).associated_of_dvd hq hlin
    refine ⟨C b, hassoc.symm.dvd.trans (dvd_iff_isRoot.mpr ?_)⟩
    simp [IsRoot.def, hb]

/-- **Polynomial power roots for an invertible operator with split minimal polynomial.**
Suppose $T$ is an invertible endomorphism of a finite-dimensional space over a field $K$ and
its minimal polynomial splits over $K$. Let $m$ be a positive integer nonzero in $K$. Some
polynomial $p$ over $K$ satisfies $p(T)^m=T$ exactly when every eigenvalue of $T$ has an
$m$th root in $K$. No diagonalizability assumption is needed.

Source: The Stacks Project, [§15.11, Lemma 15.11.2](https://stacks.math.columbia.edu/tag/09XD)
and [§10.153, Definition 10.153.1](https://stacks.math.columbia.edu/tag/04GE), for simple-root
lifting over nilpotent thickenings. The eigenvalue criterion for polynomial roots is derived here
by evaluating the residue condition at the linear factors of the minimal polynomial. -/
public theorem exists_aeval_pow_eq_iff_eigenvalue_roots (T : End K V) (hT : IsUnit T) (m : ℕ)
    (hm : (m : K) ≠ 0) (hs : (minpoly K T).Splits) :
    (∃ p : K[X], (aeval T p) ^ m = T) ↔ ∀ a : K, T.HasEigenvalue a → ∃ b : K, b ^ m = a := by
  rw [T.exists_aeval_pow_eq_iff_residue_roots hT m hm]
  simp_rw [Polynomial.quotient_pow_root_iff]
  exact forall_dvd_pow_sub_X_iff_eigenvalues T m hs

end Module.End

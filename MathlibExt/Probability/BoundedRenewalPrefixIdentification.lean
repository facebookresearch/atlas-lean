/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Finite-prefix identification of thinned bounded renewal gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies the chance of a walk avoiding a set. The stopped-sum
observations and identification of the primitive law and retention probability are local.
-/

@[expose] public section

namespace MathlibExt.Probability.BoundedRenewalPrefixIdentification

open Polynomial

/-- **Compatibility with a finite prefix of the recorded renewal gap law.**
Primitive gaps have positive integer lengths at most $M$. Their generating polynomial
$G$ has nonnegative coefficients summing to one and no constant term. Retain each
renewal independently with probability $0<p≤1$. A polynomial $F$ supplies the observed
masses at ticks zero through $M$, without conditioning on detection by the deadline.
Compatibility means that $F=pG+(1-p)GF$ in precisely those coefficients.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan analyzes hitting probabilities along walks. The bounded renewal
observation model is defined here. -/
def fits (M : ℕ) (p : ℝ) (G F : ℝ[X]) : Prop := 0 < p ∧ p ≤ 1 ∧ G.natDegree ≤ M ∧
    G.coeff 0 = 0 ∧ G.eval 1 = 1 ∧ (∀ k, 0 ≤ G.coeff k) ∧
    X ^ (M+1) ∣ F * (1 - (1-C p)*G) - C p * G

private theorem pos_degree {G : ℝ[X]} (h : G.coeff 0 = 0) (mass : G.eval 1 = 1) :
    0 < G.natDegree := by
  by_contra! z; have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero z)
  rw [h, map_zero] at e; simp [e] at mass

private theorem no_reverse {M : ℕ} {G H F : ℝ[X]} {p q : ℝ}
    (first : fits M p G F) (second : fits M q H F) (lt : p < q) : False := by
  rcases first with ⟨_,_,dg,g0,g1,ng,fg⟩
  rcases second with ⟨_,_,dh,h0,h1,nh,fh⟩
  let J := C p*G - C q*H + C (q-p)*(G*H)
  have tail : X^(M+1) ∣ J := by
    have e : J = (F*(1-(1-C q)*H)-C q*H) * (1-(1-C p)*G) -
        (F*(1-(1-C p)*G)-C p*G) * (1-(1-C q)*H) := by dsimp [J]; rw [map_sub]; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_left fh _) (dvd_mul_of_dvd_left fg _)
  have positive (i : ℕ) : 0 ≤ (G*H).coeff i := by
    rw [coeff_mul]; exact Finset.sum_nonneg (fun k _ ↦ mul_nonneg (ng _) (nh _))
  have nn (i : ℕ) : 0 ≤ J.coeff i := by
    by_cases hi : i < M+1
    · rw [(X_pow_dvd_iff.mp tail) i hi]
    · simp only [J, coeff_add, coeff_sub, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (p := G) (show G.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (p := H) (show H.natDegree < i by omega), mul_zero, sub_self,
        zero_add]; exact mul_nonneg (sub_nonneg.mpr lt.le) (positive i)
  have sum0 : ∑ i ∈ J.support, J.coeff i = 0 := by
    have ev : J.eval 1 = 0 := by simp [J,g1,h1]
    simpa [eval_eq_sum, Polynomial.sum_def] using ev
  have zero : J = 0 := by
    ext i; by_cases hi : i ∈ J.support
    · simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ nn k)).1 sum0 i hi
    · simpa using (notMem_support_iff.mp hi)
  let k := G.natDegree + H.natDegree
  have gk : G.natDegree < k := by dsimp [k]; have := pos_degree h0 h1; omega
  have hk : H.natDegree < k := by dsimp [k]; have := pos_degree g0 g1; omega
  have obs := congrArg (fun P : ℝ[X] ↦ P.coeff k) zero
  have gne : G ≠ 0 := fun h ↦ by simp [h] at g1
  have hne : H ≠ 0 := fun h ↦ by simp [h] at h1
  simp only [J,coeff_add,coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt gk,
    coeff_eq_zero_of_natDegree_lt hk, mul_zero,sub_self,zero_add,coeff_zero,k,
    coeff_mul_degree_add_degree] at obs
  exact (mul_ne_zero (sub_ne_zero.mpr lt.ne')
    (mul_ne_zero (leadingCoeff_ne_zero.mpr gne) (leadingCoeff_ne_zero.mpr hne))) obs

/-- **One prefix through the primitive duration cap identifies both renewal parameters.**
Let two positive recording probabilities at most one and two primitive gap laws on
$1,\ldots,M$ fit the same observed gap prefix through $M$. Then the recording probabilities
coincide and so do all primitive gap probabilities. Nothing is assumed about observed
masses beyond the cap. No strictly positive mass at tick one or at tick $M$ is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan bounds avoidance of a set by a walk. Recovery of both the
primitive law and the recording rate is proved here. -/
theorem identify {M : ℕ} {p q : ℝ} {G H F : ℝ[X]} (f : fits M p G F) (h : fits M q H F) :
    p = q ∧ G = H := by
  have eq : p = q := le_antisymm (le_of_not_gt (fun t ↦ no_reverse h f t))
    (le_of_not_gt (fun t ↦ no_reverse f h t))
  subst q; refine ⟨rfl,?_⟩
  obtain ⟨hp,_,dg,_,_,_,fg⟩ := f; obtain ⟨_,_,dh,_,_,_,fh⟩ := h
  have tail : X^(M+1) ∣ C p * (G-H) := by
    have e : C p * (G-H) = (F*(1-(1-C p)*H)-C p*H) * (1-(1-C p)*G) -
        (F*(1-(1-C p)*G)-C p*G) * (1-(1-C p)*H) := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_left fh _) (dvd_mul_of_dvd_left fg _)
  ext i; by_cases hi : i < M+1
  · have t := (X_pow_dvd_iff.mp tail) i hi
    simp only [coeff_C_mul,coeff_sub] at t
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left hp.ne')
  · rw [coeff_eq_zero_of_natDegree_lt (p := G) (show G.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (p := H) (show H.natDegree < i by omega)]

end MathlibExt.Probability.BoundedRenewalPrefixIdentification

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

/-!
# The formal derivative test for a reduced rational abscissa

The quotient rule is independent of the chosen fraction representative. In lowest terms,
a vanishing numerator in the quotient rule forces each polynomial to divide its own
derivative. Comparing degrees handles both finite and zero characteristic.
-/

namespace MathlibExt.NumberTheory
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

private def quotientRule (u v : K[X]) : RatFunc K :=
  RatFunc.mk (derivative u*v-u*derivative v) (v^2)
private lemma scaleRule {u v a : K[X]} (hv : v ≠ 0) (ha : a ≠ 0) :
    quotientRule (a*u) (a*v) = quotientRule u v := by
  simp only [quotientRule,RatFunc.mk_eq_div,derivative_mul,map_sub,map_mul,map_add,map_pow]
  field_simp [RatFunc.algebraMap_ne_zero ha,RatFunc.algebraMap_ne_zero hv]; ring

/-- Formal differentiation of rational functions via the quotient rule. -/
public def reducedAbscissaDerivative (r : RatFunc K) : RatFunc K :=
  r.liftOn' quotientRule (fun hv ha ↦ scaleRule hv ha)
private lemma rule (u v : K[X]) : reducedAbscissaDerivative (RatFunc.mk u v) = quotientRule u v :=
  RatFunc.liftOn'_mk u v quotientRule (fun _ ↦ by simp [quotientRule]) _
private lemma selfdvd {u : K[X]} (h : u ∣ derivative u) : derivative u = 0 := by
  by_contra hn
  have d : u.natDegree ≠ 0 := by
    intro e
    rw [eq_C_of_natDegree_eq_zero e,derivative_C] at hn; contradiction
  exact (not_le_of_gt (natDegree_derivative_lt d)) (natDegree_le_of_dvd h hn)

/-- **Zero derivative of a reduced rational abscissa is detected on both polynomials.**
In positive characteristic the numerator and denominator are polynomials in $X^p$; their
coefficients need not be $p$-th powers. In characteristic zero both polynomials are constant.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 6,
Lemma 6.1, pp. 1–2, <https://math.mit.edu/classes/18.783/2019/LectureNotes6.pdf>.
This is the rational-function test used for standard abscissae, not an isogeny classification. -/
public theorem reduced_isogeny_abscissa_derivative_zero (u v : K[X]) (h : IsCoprime u v)
    (hv : v ≠ 0) :
    let z := reducedAbscissaDerivative (RatFunc.mk u v) = 0
    (z ↔ derivative u = 0 ∧ derivative v = 0) ∧
      (∀ (p : ℕ) [CharP K p], p.Prime → (z ↔ ∃ a b : K[X], u = expand K p a ∧ v = expand K p b)) ∧
      (∀ [CharZero K], z ↔ ∃ a b : K, u = C a ∧ v = C b) := by
  intro z
  have test : z ↔ derivative u = 0 ∧ derivative v = 0 := by
    dsimp [z]; rw [rule,quotientRule,RatFunc.mk_eq_div,div_eq_zero_iff]
    simp only [map_eq_zero_iff _ (RatFunc.algebraMap_injective K),pow_ne_zero 2 hv,
      or_false,sub_eq_zero]
    constructor
    · intro e
      exact ⟨selfdvd (h.dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_right u _)),
        selfdvd (h.symm.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left v _))⟩
    · rintro ⟨a,b⟩; simp [a,b]
  refine ⟨test,?_,?_⟩
  · intro p _ hp; rw [test]; constructor
    · rintro ⟨a,b⟩; exact ⟨_,_,(expand_contract p a hp.ne_zero).symm,
        (expand_contract p b hp.ne_zero).symm⟩
    · rintro ⟨a,b,rfl,rfl⟩; simp [derivative_expand]
  · intro _; rw [test]; constructor
    · rintro ⟨a,b⟩; exact ⟨_,_,eq_C_of_derivative_eq_zero a,eq_C_of_derivative_eq_zero b⟩
    · rintro ⟨a,b,rfl,rfl⟩; simp

end
end MathlibExt.NumberTheory

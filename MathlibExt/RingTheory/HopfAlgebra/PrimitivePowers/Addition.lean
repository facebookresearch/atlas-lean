/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic

/-!
# The mixed coefficients of formal addition
-/

@[expose] public noncomputable section
open Polynomial
namespace Polynomial.PrimitivePowers
variable {K : Type*} [Field K]

-- An equality in two algebraically independent variables, not just on pairs of scalars.
def FormalAdditive (f : K[X]) : Prop :=
  taylor (X : K[X]) (f.map C) = f.map C + C f

lemma addition_coeff (f : K[X]) (i j : ℕ) :
    (((taylor (X : K[X]) (f.map C)).coeff i).coeff j) =
      ((j + i).choose i : K) * f.coeff (j + i) := by
  rw [taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X, hasseDeriv_coeff]

lemma zero_coeff {f : K[X]} (h : FormalAdditive f) : f.coeff 0 = 0 := by
  have hr := congrArg (fun g : K[X][X] => (g.coeff 0).coeff 0) h
  simp only [addition_coeff, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    coeff_add, coeff_map, coeff_C_zero] at hr
  exact (add_left_cancel (show f.coeff 0 + f.coeff 0 = f.coeff 0 + 0 by simpa using hr.symm))

lemma mixed_zero {f : K[X]} (h : FormalAdditive f) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    ((j + i).choose i : K) * f.coeff (j + i) = 0 := by
  have hr := congrArg (fun g : K[X][X] => (g.coeff i).coeff j) h
  simpa only [addition_coeff, coeff_add, coeff_map, coeff_C, ite_eq_right hi, ite_eq_right hj,
    coeff_zero, add_zero] using hr

/-- **Formal additivity forces every supported exponent to be a Frobenius power.**
Over a field of prime characteristic $p$, if $f(U+V)=f(U)+f(V)$ as a formal identity,
every nonzero coefficient of $f$ has exponent $p^i$ for a nonnegative integer $i$.
In particular the constant coefficient is zero.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 7, printed p. 291 (prime field), in the ordinary tensor-product case: even-degree
generator or characteristic two, as distinguished in Example 3C.1, printed p. 284.
The coefficient formulation over any field of that characteristic is derived here. -/
lemma powers_of_formal (p : ℕ) [Fact p.Prime] [CharP K p] {f : K[X]} (h : FormalAdditive f)
    {n : ℕ} (hn : f.coeff n ≠ 0) : ∃ i : ℕ, n = p ^ i := by
  have hpos : 0 < n := Nat.pos_of_ne_zero fun he => hn (he ▸ zero_coeff h)
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hpos ?_⟩
  intro i hi
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  have e := mixed_zero h (i := i) (j := n - i) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : i ≤ n)] at e
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff K p _).mp
    ((mul_eq_zero.mp e).resolve_right hn))

lemma eval_add_of_powers (p : ℕ) [Fact p.Prime] [CharP K p] {f : K[X]}
    (hf : ∀ n, f.coeff n ≠ 0 → ∃ i : ℕ, n = p ^ i)
    {S : Type*} [CommRing S] [Algebra K S] (u v : S) :
    aeval (u + v) f = aeval u f + aeval v f := by
  nontriviality S
  let _ : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  conv_rhs => rw [f.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, aeval_X, aeval_C, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn; obtain ⟨i, hi⟩ := hf n (mem_support_iff.mp hn)
  rw [hi, add_pow_char_pow, mul_add]

end Polynomial.PrimitivePowers

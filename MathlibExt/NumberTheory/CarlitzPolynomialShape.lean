/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

/-!
# The shape and separability of Carlitz polynomials

Iterate the additive polynomial for the indeterminate, then extend by linearity over the
prime field. The powers of the prime in the leading terms distinguish the successive iterates.

## References

* Keith Conrad, *Carlitz extensions*, §2, pp. 1–3,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/carlitz.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial Finset

private noncomputable def iter (p : ℕ) : ℕ → ((ZMod p)[X])[X]
  | 0 => X
  | n+1 => (iter p n)^p + C X * iter p n

/-- The Carlitz polynomial attached to $M$, with $[T](X)=X^p+TX$. -/
public noncomputable def carlitzAction (p : ℕ) (M : (ZMod p)[X]) : ((ZMod p)[X])[X] :=
  ∑ i ∈ M.support, C (C (M.coeff i)) * iter p i

private lemma carlitzAction_eq_sum (p : ℕ) (M : (ZMod p)[X]) :
    carlitzAction p M = M.sum fun i c ↦ C (C c) * iter p i := rfl

private lemma carlitzAction_X_pow (p n : ℕ) : carlitzAction p (X ^ n) = iter p n := by
  rw [carlitzAction_eq_sum, X_pow_eq_monomial]
  exact (sum_monomial_index _ _ (by simp)).trans (by simp)

/-- **Carlitz polynomial of a constant.** For any natural number $p$ and any $c$ in
$\mathbb Z/p$, the polynomial attached to the constant $c$ of $(\mathbb Z/p)[T]$ is $cX$. -/
public theorem carlitzAction_C (p : ℕ) (c : ZMod p) : carlitzAction p (C c) = C (C c) * X := by
  rw [carlitzAction_eq_sum, sum_C_index (by simp)]
  rfl

/-- **Additivity of the Carlitz polynomial in $M$.** For any natural number $p$ and any $M$, $N$
in $(\mathbb Z/p)[T]$, the polynomial attached to $M+N$ is the sum of those attached to $M$ and
$N$. -/
public theorem carlitzAction_add (p : ℕ) (M N : (ZMod p)[X]) :
    carlitzAction p (M + N) = carlitzAction p M + carlitzAction p N := by
  simp only [carlitzAction_eq_sum]
  exact sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])

/-- **Scaling the Carlitz polynomial by a constant.** For any natural number $p$, any $c$ in
$\mathbb Z/p$ and any $M$ in $(\mathbb Z/p)[T]$, the polynomial attached to $cM$ is $c$ times
the polynomial attached to $M$. -/
public theorem carlitzAction_C_mul (p : ℕ) (c : ZMod p) (M : (ZMod p)[X]) :
    carlitzAction p (C c * M) = C (C c) * carlitzAction p M := by
  simp only [carlitzAction_eq_sum, ← smul_eq_C_mul]
  rw [sum_smul_index _ _ _ (fun _ ↦ by simp)]
  simp [Polynomial.sum, Finset.smul_sum, mul_smul]

/-- **Carlitz polynomial of the next power of $T$.** For any natural numbers $p$ and $n$, the
polynomial attached to $T^{n+1}$ is $f^p+Tf$, where $f$ is the polynomial attached to $T^n$;
the polynomial attached to $T^0=1$ is $X$. -/
public theorem carlitzAction_X_pow_succ (p n : ℕ) :
    carlitzAction p (X ^ (n + 1)) = carlitzAction p (X ^ n) ^ p + C X * carlitzAction p (X ^ n) ∧
      carlitzAction p 1 = X := by
  refine ⟨by simp only [carlitzAction_X_pow, iter], ?_⟩
  rw [← pow_zero (X : (ZMod p)[X]), carlitzAction_X_pow, iter]

/-- **Carlitz polynomial of $T$.** For any natural number $p$, the polynomial attached to $T$
is $X^p+TX$. -/
public theorem carlitzAction_X (p : ℕ) : carlitzAction p X = X ^ p + C X * X := by
  rw [← pow_one (X : (ZMod p)[X]), carlitzAction_X_pow, iter, iter, pow_one]

private lemma top (p : ℕ) [Fact p.Prime] (n : ℕ) : (iter p n).Monic ∧ (iter p n).natDegree=p^n := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have lt : (C (X:(ZMod p)[X])*iter p n).degree < ((iter p n)^p).degree := by
      apply degree_lt_degree (le_trans (natDegree_C_mul_le ..) ih.2.le |>.trans_lt ?_)
      rw [natDegree_pow,ih.2]
      exact lt_mul_of_one_lt_left (pow_pos hp.pos _) hp.one_lt
    refine ⟨(ih.1.pow p).add_of_left lt,?_⟩
    rw [iter,natDegree_add_eq_left_of_degree_lt lt,natDegree_pow,ih.2,pow_succ]; ring
private lemma diff (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (iter p n).derivative = C ((X:(ZMod p)[X])^n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih => simp [iter,derivative_pow,ih,pow_succ,mul_comm]
private lemma sparse (p : ℕ) [Fact p.Prime] (n e : ℕ) (he : ∀ j : ℕ, e ≠ p^j) :
    (iter p n).coeff e = 0 := by
  have hp : p.Prime := Fact.out
  induction n generalizing e with
  | zero => have h : e ≠ 1 := by simpa using he 0
            simp [iter,coeff_X,h.symm]
  | succ n ih =>
    rw [iter,coeff_add,coeff_C_mul,ih _ he,mul_zero,add_zero,← map_frobenius_expand,coeff_map,
      coeff_expand hp.pos]; split_ifs with h
    · rw [ih, map_zero]; intro j hj; apply he (j+1); rw [pow_succ',← hj,Nat.mul_div_cancel' h]
    · exact map_zero _

/-- **Degree, coefficients and separability of the Carlitz polynomial.**
For a prime $p$ and nonzero $M$ in $\mathbb F_p[T]$, the Carlitz polynomial $[M](X)$ has
$X$-degree $p^{\deg M}$, leading coefficient equal to the leading coefficient of $M$, and
only powers $X^{p^j}$ occur. Its linear coefficient and its derivative are $M$ (a constant
as a polynomial in $X$), so it is separable over $\mathbb F_p(T)$.

Source: Keith Conrad, *Carlitz extensions*, §2, Theorem 2.5, p. 2, Corollary 2.8 and
Theorem 2.9, p. 3, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/carlitz.pdf>. -/
public theorem carlitz_polynomial_shape (p : ℕ) [Fact p.Prime] (M : (ZMod p)[X]) (hM : M ≠ 0) :
    let f := carlitzAction p M
    f.natDegree = p ^ M.natDegree ∧ f.leadingCoeff = C M.leadingCoeff ∧
      (∀ e ∈ f.support, ∃ j : ℕ, e = p ^ j) ∧ f.coeff 1 = M ∧ f.derivative = C M ∧
      (f.map (algebraMap (ZMod p)[X] (RatFunc (ZMod p)))).Separable := by
  classical intro f; have hp : p.Prime := Fact.out
  have hs (i : ℕ) (hi : i ∈ M.support) : i ≤ M.natDegree :=
    le_natDegree_of_ne_zero (mem_support_iff.mp hi)
  have lead : f.coeff (p^M.natDegree) = C M.leadingCoeff := by
    dsimp [f,carlitzAction]; rw [finsetSum_coeff,sum_eq_single M.natDegree]
    · rw [coeff_C_mul,← (top p M.natDegree).2,(iter p M.natDegree).coeff_natDegree,
        (top p _).1.leadingCoeff,mul_one,coeff_natDegree]
    · intro j hj hne; rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p := iter p j) _,mul_zero]
      rw [(top p j).2]; exact pow_lt_pow_right₀ hp.one_lt (lt_of_le_of_ne (hs j hj) hne)
    · intro h; exact (h (natDegree_mem_support_of_ne_zero hM)).elim
  have deg : f.natDegree = p^M.natDegree := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ (fun j hj ↦ (natDegree_C_mul_le ..).trans
      ((top p j).2.le.trans (pow_le_pow_right₀ hp.one_le (hs j hj)))))
    (by rwa [lead,C_ne_zero,leadingCoeff_ne_zero])
  have der : f.derivative = C M := by
    dsimp [f,carlitzAction]; simp only [derivative_sum,derivative_C_mul,diff,← map_mul,← map_sum]
    exact congrArg C (sum_C_mul_X_pow_eq M)
  refine ⟨deg,by rwa [← coeff_natDegree,deg],?_,?_,der,?_⟩
  · intro e he; by_contra! H; apply (mem_support_iff.mp he)
    dsimp [f,carlitzAction]; rw [finsetSum_coeff]
    exact sum_eq_zero fun i _ ↦ by simp [coeff_C_mul,sparse p i e H]
  · have h := congrArg (fun g : ((ZMod p)[X])[X] ↦ g.coeff 0) der; simpa [coeff_derivative] using h
  · rw [separable_def,derivative_map,der,map_C]
    refine ⟨0,C (((algebraMap _ (RatFunc (ZMod p))) M)⁻¹),?_⟩
    rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero hM),map_one]

end MathlibExt.NumberTheory

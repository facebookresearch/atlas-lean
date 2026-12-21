/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Digits of a product of packed polynomials

Lift residues before multiplying. Bounding the number of terms in a convolution by the
number of input coefficients guarantees that extracting one digit never loses a carry.
-/

namespace MetaMathlibExt
open Polynomial Finset

/-- **Integer lift of a polynomial over `ZMod p`, through degree $d$.** The polynomial over
$\mathbb N$ whose coefficients of degree $0$ through $d$ are the values `ZMod.val` of those of $f$:
the least nonnegative representatives when $p>0$, and the absolute values when $p=0$.
Coefficients of $f$ above degree $d$ are discarded. -/
@[expose] public noncomputable def kroneckerLift {p : ℕ} (d : ℕ) (f : (ZMod p)[X]) : ℕ[X] :=
  ∑ i ∈ range (d + 1), monomial i (f.coeff i).val

private lemma liftCoeff {p d i : ℕ} (f : (ZMod p)[X]) (h : f.natDegree ≤ d) :
    (kroneckerLift d f).coeff i = (f.coeff i).val := by
  classical
  by_cases hi : i < d+1
  · simp only [kroneckerLift,finsetSum_coeff,coeff_monomial_apply]; simp [hi]
  · have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega)
    simp only [kroneckerLift,finsetSum_coeff,coeff_monomial_apply]; simp [hi,hz]

private lemma digit_sum (n k B : ℕ) (hB : 0 < B) (c : ℕ → ℕ) (hc : ∀ i, c i < B) :
    (∑ i ∈ range n, c i * B ^ i) / B ^ k % B = if k < n then c k else 0 := by
  induction n generalizing k c with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']; simp only [pow_zero,mul_one,pow_succ]
    rw [show (∑ x ∈ range n, c (x+1)*(B^x*B))=(∑ x ∈ range n,c (x+1)*B^x)*B by
      rw [sum_mul]; apply sum_congr rfl; intro _ _; ring]
    cases k with
    | zero => simp [Nat.add_mod,Nat.mod_eq_of_lt (hc 0)]
    | succ k =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,mul_comm _ B,Nat.mul_add_div hB,
        Nat.div_eq_of_lt (hc 0),add_zero]
      simpa using ih k (fun j ↦ c (j+1)) (fun j ↦ hc _)

/-- **Every digit of a Kronecker product gives its unreduced convolution coefficient.**
Let $f,g\in\mathbb F_p[x]$ have degree at most $d$, lift their coefficients to $\{0,\dots,p-1\}$,
and let $B=2^m$ with $(d+1)(p-1)^2<B$. Then the $k$-th base-$B$ digit of $F(B)G(B)$ is the $k$-th
coefficient of the integer product $FG$, and its reduction mod $p$ is the $k$-th coefficient of
$fg$. No running-time bound is asserted. The source chooses a logarithmic block width; the
bound here is a sufficient carry-free condition without logarithms, derived here, and can allow
fewer bits.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 3,
§3.6, p. 13, <https://math.mit.edu/classes/18.783/2019/LectureNotes3.pdf#page=13>. -/
public theorem kronecker_substitution_recovers_prime_field_product_coefficients
    {p d m : ℕ} (hp : p.Prime) (f g : (ZMod p)[X]) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (wide : (d + 1) * (p - 1) ^ 2 < 2 ^ m) :
    let F := kroneckerLift d f
    let G := kroneckerLift d g
    let B := 2 ^ m
    let P := F.eval B * G.eval B
    ∀ k, P / B ^ k % B = (F * G).coeff k ∧ ((P / B ^ k % B : ℕ) : ZMod p) = (f * g).coeff k := by
  classical
  let primeNonzero : NeZero p := ⟨hp.ne_zero⟩
  intro F G B P k
  have cF (i) : F.coeff i=(f.coeff i).val := liftCoeff f hf
  have cG (i) : G.coeff i=(g.coeff i).val := liftCoeff g hg
  have bound (i : ℕ) : (F*G).coeff i < B := by
    apply lt_of_le_of_lt _ wide
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc _ ≤ ∑ j ∈ range (i+1), (if j<d+1 then (p-1)^2 else 0) := by
              apply sum_le_sum; intro j _; split_ifs with h
              · change F.coeff j*G.coeff (i-j)≤_; rw [cF,cG,pow_two]
                exact Nat.mul_le_mul (by have H : (f.coeff j).val<p := ZMod.val_lt _; omega)
                  (by have H : (g.coeff (i-j)).val<p := ZMod.val_lt _; omega)
              · rw [cF,coeff_eq_zero_of_natDegree_lt (show f.natDegree < j by omega)]; simp
         _ ≤ ∑ j ∈ range (d+1), (p-1)^2 := by
              rw [←sum_filter]; apply sum_le_sum_of_subset_of_nonneg
              · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
              · intros; omega
         _ = _ := by simp
  have dig : P / B^k % B=(F*G).coeff k := by
    change F.eval B*G.eval B / B^k % B=_
    rw [←eval_mul,eval_eq_sum_range,digit_sum _ _ _ (by positivity) _ bound]
    split_ifs with h
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  refine ⟨dig,?_⟩; rw [dig,coeff_mul,coeff_mul,Nat.cast_sum]; apply sum_congr rfl
  intro ij _; rw [Nat.cast_mul,cF,cG]; simp

end MetaMathlibExt

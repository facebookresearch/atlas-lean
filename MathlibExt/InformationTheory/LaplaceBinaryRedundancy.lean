/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Laplace's binary code assignment and redundancy.** For a length-$n$ binary word with $w$
ones, assign probability $Q_n(w)=1/((n+1)\binom nw)$. The ratios for appending a one or zero
are $(w+1)/(n+2)$ and $(n-w+1)/(n+2)$, respectively, for $0\le w\le n$. Under independent
Bernoulli draws with success probability $t\in[0,1]$, let $B$ be the binomial law of the
number of ones. The expected excess ideal code length in nats, relative to the true word law,
is $\log(n+1)-H(B)$ and therefore at most $\log(n+1)$. Equality is attained by a deterministic
source. In particular the worst-case redundancy is exactly $\log(n+1)$ at every blocklength.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.5, Remark 13.5 and (13.30)–(13.31), p. 254, gives the binary Laplace
assignment, the add-one rule, the ideal-length redundancy and its endpoint values in bits. This
formalization rewrites the redundancy using binomial entropy in nats and proves the exact maximum
at every blocklength.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem laplace_binary_redundancy (n : ℕ) :
    let Q := fun n w : ℕ => 1 / (((n:ℝ)+1)*n.choose w)
    let P := fun (t : ℝ) (w : ℕ) => t^w*(1-t)^(n-w)
    let B := fun t w => (n.choose w:ℝ)*P t w
    let red := fun t => ∑ w ∈ range (n+1), B t w * log (P t w / Q n w)
    (∀ w ≤ n, Q (n+1) (w+1)/Q n w = ((w:ℝ)+1)/(n+2) ∧
      Q (n+1) w/Q n w = ((n:ℝ)-w+1)/(n+2)) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∑ w ∈ range (n+1), B t w = 1 ∧
      red t = log (n+1) + ∑ w ∈ range (n+1), B t w*log (B t w) ∧ red t ≤ log (n+1)) ∧
    red 0 = log (n+1) := by
  intro Q P B red
  constructor
  · intro w hw
    have pos := Nat.choose_pos hw
    have p1 := Nat.choose_pos (Nat.succ_le_succ hw)
    have p0 := Nat.choose_pos (Nat.le_succ_of_le hw)
    have a := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq n w)
    have b := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq n w)
    push_cast at a b; rw [Nat.cast_sub (by omega : w ≤ n+1)] at b; push_cast at b
    dsimp only [Q]; push_cast; constructor <;> field_simp <;> nlinarith
  have law (t : ℝ) : ∑ w ∈ range (n+1), B t w = 1 := by
    dsimp only [B,P]; simp_rw [mul_comm (↑(n.choose _) : ℝ)]; rw [← add_pow]; simp
  have formula t : red t = log (n+1) + ∑ w ∈ range (n+1), B t w*log (B t w) := by
    have term (w) (hw : w ∈ range (n+1)) : B t w * log (P t w / Q n w) =
        B t w*log (n+1) + B t w*log (B t w) := by
      have id : P t w / Q n w = ((n:ℝ)+1)*B t w := by
        dsimp [Q,B]; rw [div_div_eq_mul_div,div_one]; ring
      rw [id]; by_cases z : B t w=0
      · simp [z]
      · rw [log_mul (by positivity) z,mul_add]
    dsimp only [red]; rw [sum_congr rfl term,sum_add_distrib,← sum_mul,law,one_mul]
  refine ⟨?_,?_⟩
  · intro t ht; refine ⟨law _,formula _,?_⟩; rw [formula]; apply add_le_of_nonpos_right
    have b0 w : 0 ≤ B t w :=
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _))
    apply sum_nonpos; intro w hw
    exact mul_nonpos_of_nonneg_of_nonpos (b0 w)
      (log_nonpos (b0 _) ((single_le_sum (fun j _ => b0 j) hw).trans_eq (law t)))
  · rw [formula]; have e (w) : B 0 w*log (B 0 w) = 0 := by cases w <;> simp [B,P]
    simp [e]

end InformationTheory

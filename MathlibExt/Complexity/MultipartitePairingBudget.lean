/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

/-- **Count ordered and oriented exhausting pairs from their remaining class sizes.**
With $2s$ distinct items in classes and $s$ steps left, choose one item in each of two
different ordered classes, delete both and continue. The order of the steps and the order
of the two ends both count; divide by $2^s s!$ to forget these orders. The base value is
one for a completed sequence. This recursive count is used only when the total is $2s$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.38(a,c), p. 278, which asks for the four-pair-class count and
an upper bound via the choices after each pairing. The labeled ordered, endpoint-oriented
pairing recursion and its bound for unequal class sizes of even total are proved here, plus the
60 count at four classes of size two. No functional moment inequality is claimed. -/
def orientedClassPairings {q : ℕ} : ℕ → (Fin q → ℕ) → ℕ
  | 0, _ => 1
  | s+1, b => ∑ i,∑ j,if i = j then 0 else b i*b j*orientedClassPairings s
      (fun k => if k=i ∨ k=j then b k-1 else b k)

/-- **A balanced occupancy gives an upper bound on the number of multipartite pairings.**
For nonempty class index set of size $q$, let the class sizes sum to $2s$. The number of
ordered, oriented cross-class pairing sequences is at most $(4(1-1/q))^s(s!)^2$.
Without endpoint orientations this gives $(2(1-1/q))^s(s!)^2$. Four classes of two items
have exactly $60\cdot 2^4\cdot4!$ ordered oriented sequences, or 60 unordered pairings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.38(a,c), p. 278, which asks for the four-pair-class count and
an upper bound via the choices after each pairing. The labeled ordered, endpoint-oriented
pairing recursion and its bound for unequal class sizes of even total are proved here, plus the
60 count at four classes of size two. No functional moment inequality is claimed. -/
theorem multipartite_pairing_budget :
    (∀ {q s : ℕ}, 0 < q → ∀ b : Fin q → ℕ, (∑ i,b i)=2*s →
      (orientedClassPairings s b : ℝ) ≤ (4*(1-1/(q:ℝ)))^s*(s.factorial:ℝ)^2) ∧
      orientedClassPairings (q := 4) 4 (fun _ => 2) = 60 * 2^4 * (4:ℕ).factorial := by
  constructor
  · intro q s hq; induction s with
    | zero => intro b _; simp [orientedClassPairings]
    | succ s ih =>
      intro b total; let C : ℝ := 4*(1-1/(q:ℝ)); let m := ((s:ℝ)+1)
      have qp : 0<(q:ℝ) := Nat.cast_pos.mpr hq
      have cp : 0≤C := by
        dsimp [C]; have q1 : (1:ℝ)≤q := by exact_mod_cast hq
        have := (div_le_one qp).mpr q1; linarith
      let U := C^s*(s.factorial:ℝ)^2; have up : 0≤U := by dsimp [U]; positivity
      have term (i j : Fin q) :
          ((if i=j then 0 else b i*b j*orientedClassPairings s
            (fun k => if k=i ∨ k=j then b k-1 else b k) : ℕ):ℝ) ≤
          (if i=j then 0 else (b i:ℝ)*b j)*U := by
        by_cases same : i=j
        · simp [same]
        · simp only [same,ite_false,Nat.cast_mul]
          by_cases bi : b i=0
          · simp [bi]
          by_cases bj : b j=0
          · simp [bj]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply ih
          let b' k := if k=i ∨ k=j then b k-1 else b k
          have point k : b' k+(if k=i then 1 else 0)+(if k=j then 1 else 0)=b k := by
            by_cases x : k=i <;> by_cases y : k=j <;> simp_all [b'] <;> omega
          have st := sum_congr (s₁ := (univ : Finset (Fin q))) rfl (fun k _ => point k)
          simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at st
          change (∑ k,b' k)+1+1 = ∑ k,b k at st
          rw [total] at st; change (∑ k,b' k)=2*s; omega
      have mt : (∑ i,(b i:ℝ))=2*m := by dsimp [m]; exact_mod_cast total
      have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin q)) (fun i => (b i:ℝ)) (fun _ => (1:ℝ))
      simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cs
      have row i : (∑ j : Fin q,if i=j then (0:ℝ) else (b i:ℝ)*b j)=
          (b i:ℝ)*(∑ j,(b j:ℝ))-(b i:ℝ)^2 := by
        rw [mul_sum]
        have e j : (if i=j then (0:ℝ) else (b i:ℝ)*b j) =
            (b i:ℝ)*b j-(if i=j then (b i:ℝ)*b j else 0) := by split_ifs <;> ring
        simp_rw [e,sum_sub_distrib]; simp [sq]
      have choices : (∑ i,∑ j : Fin q,if i=j then (0:ℝ) else (b i:ℝ)*b j) ≤ C*m^2 := by
        simp_rw [row,sum_sub_distrib,← sum_mul,mt]; dsimp [C]; rw [mt] at cs
        field_simp; nlinarith only [cs]
      rw [orientedClassPairings,Nat.cast_sum]; simp_rw [Nat.cast_sum]
      calc _ ≤ ∑ i,∑ j,(if i=j then 0 else (b i:ℝ)*b j)*U :=
              sum_le_sum fun i _ => sum_le_sum fun j _ => term i j
           _ ≤ (C*m^2)*U := by simp_rw [← sum_mul]; exact mul_le_mul_of_nonneg_right choices up
           _ = _ := by dsimp [U,C,m]; rw [Nat.factorial_succ,pow_succ]; push_cast; ring
  · decide +kernel

end MathlibExt.Complexity

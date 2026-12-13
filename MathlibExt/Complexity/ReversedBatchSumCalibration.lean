/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial
open scoped Polynomial

/-- **Unoriented pair and triple sums calibrate two unrelated whole-batch reversals.**
Sample a finite integer score independently in each batch. A detector can replace
the sum by its reflection about half the known maximum total, with unrelated
probabilities for pairs and triples. Even if one or both detectors flip fairly, the
two complete histograms recover a nonsymmetric parent and both reversal probabilities
up to simultaneous reversal and complementation. The pair report alone can miss
genuinely distinct strictly positive three-score laws, not just their orientation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite sampling. The
inverse with two unrelated reversal probabilities is proved here. -/
theorem reversed_batch_sum_calibration (n : ℕ) (P Q : ℝ[X]) (dp : P.natDegree ≤ n)
    (dq : Q.natDegree ≤ n) (unit : P.eval 1 = 1) (unit' : Q.eval 1 = 1)
    (asym : P ≠ reflect n P) (s t u v : ℝ) :
    let H := fun (k : ℕ) w (p : ℝ[X]) => C (1-w)*p^k+C w*(reflect n p)^k
    (H 2 s P=H 2 u Q ∧ H 3 t P=H 3 v Q) ↔
      (Q=P ∧ u=s ∧ v=t) ∨ (Q=reflect n P ∧ u=1-s ∧ v=1-t) := by
  intro H; let R := reflect n P; let U := reflect n Q
  have rev (f : ℝ[X]) (d : f.natDegree≤n) (k : ℕ) : reflect (k*n) (f^k)=(reflect n f)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,pow_succ,reflect_mul _ _ ((natDegree_pow_le.trans (by gcongr))) d,
        ih,pow_succ]
  have sym (k : ℕ) w (f : ℝ[X]) (d : f.natDegree≤n) :
      H k w f+reflect (k*n) (H k w f)=f^k+(reflect n f)^k := by
    have dr := (natDegree_reflect_le (N := n) (p := f)).trans (max_eq_left d).le
    dsimp only [H]
    rw [reflect_add,reflect_C_mul,reflect_C_mul,rev _ d,rev _ dr,reflect_reflect]
    simp only [map_sub,map_one]; ring
  have reflectUnit (f : ℝ[X]) (d : f.natDegree≤n) (one : f.eval 1=1) : (reflect n f).eval 1=1 := by
    let _ : Invertible (1:ℝ) := invertibleOfNonzero one_ne_zero
    have h := eval₂_reflect_mul_pow (RingHom.id ℝ) (1:ℝ) n f d; simpa [one] using h
  have er := reflectUnit _ dp unit; have eu := reflectUnit _ dq unit'
  have non : P^2≠R^2 ∧ P^3≠R^3 := by
    have n1 : P+R≠0 := by intro e; have z := congrArg (eval 1) e; simp [R,unit,er] at z
    have n2 : P^2+P*R+R^2≠0 := by intro e; have z := congrArg (eval 1) e; norm_num [R,unit,er] at z
    constructor
    · intro e; apply asym
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show (P-R)*(P+R)=0 by linear_combination e)).resolve_right n1)
    · intro e; apply asym
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show (P-R)*(P^2+P*R+R^2)=0 by linear_combination e)).resolve_right n2)
  have gains k a b (ne : P^k≠R^k) (eq : H k a P=H k b P) : a=b := by
    dsimp only [H] at eq; simp only [map_sub,map_one] at eq
    have z : (C a-C b)*(P^k-R^k)=0 := by dsimp only [R]; linear_combination -eq
    exact C_injective (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)))
  have swapped k a : H k a R=H k (1-a) P := by
    dsimp only [H,R]; simp only [reflect_reflect,map_sub,map_one]; ring
  constructor
  · rintro ⟨two,three⟩
    have same k a b (e : H k a P=H k b Q) : P^k+R^k=Q^k+U^k := by rw [←sym k a P dp,←sym k b Q dq,e]
    have h2 := same 2 s u two; have h3 := same 3 t v three
    let A := P+R; let B := Q+U; let Z := P^2+R^2
    have bran : (A-B)*(3*Z-(A^2+A*B+B^2))=0 := by
      dsimp only [A,B,Z]; linear_combination 2*h3-3*(Q+U)*h2
    have live : 3*Z-(A^2+A*B+B^2)≠0 := by
      intro e; have z := congrArg (eval 1) e; norm_num [A,B,Z,R,U,unit,unit',er,eu] at z
    have sum := sub_eq_zero.mp ((mul_eq_zero.mp bran).resolve_right live); dsimp only [A,B] at sum
    have root : (Q-P)*(Q-R)=0 := by
      exact (mul_eq_zero.mp (show (2:ℝ[X])*((Q-P)*(Q-R))=0 by
        linear_combination (P+R-Q+U)*sum-h2)).resolve_left (by norm_num)
    rcases mul_eq_zero.mp root with eq|eq
    · have eq := sub_eq_zero.mp eq; subst Q
      exact Or.inl ⟨rfl,(gains 2 _ _ non.1 two).symm,(gains 3 _ _ non.2 three).symm⟩
    · have eq := sub_eq_zero.mp eq; rw [eq,swapped] at two three
      exact Or.inr ⟨eq,by linarith only [gains 2 _ _ non.1 two],
        by linarith only [gains 3 _ _ non.2 three]⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact ⟨rfl,rfl⟩
    · change _=H 2 (1-s) R ∧ _=H 3 (1-t) R
      rw [swapped,swapped,sub_sub_cancel,sub_sub_cancel]; exact ⟨rfl,rfl⟩

end MathlibExt.Probability

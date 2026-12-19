/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real Finset
open scoped BigOperators

/-- **Independent subset selection maximizes spectral entropy at fixed interior influences.**
For a real cube score of energy one, let $P$ be its squared Walsh spectrum and $Q$ the law
of independent inclusion with the same coordinate marginals. If every influence lies strictly
between zero and one, the sum of the binary influence entropies minus the entropy of $P$ is
exactly $D(P\|Q)$. Equality in the entropy bound occurs precisely when $P=Q$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.20, p. 48, identifies the influence of a coordinate with the
energy on frequencies containing it. The entropy comparison to independent frequency inclusion,
the exact divergence gap and the equality criterion below are proved here for unit-energy real
tables with interior coordinate influences, using natural logarithms. -/
theorem walsh_entropy_influence_envelope {n : ℕ} (f : BoolCube n → ℝ) (unit : (𝔼 x, f x ^ 2) = 1)
    (int : ∀ i, boolInfluence f i ∈ Set.Ioo (0 : ℝ) 1) :
    let P := fun S => boolFourierCoeff n f S^2
    let p := boolInfluence f
    let Q := fun S : Finset (Fin n) => (∏ i∈S,p i)*∏ i∈univ \ S,(1-p i)
    let H := -(∑ S,P S*log (P S))
    let B := ∑ i,-(p i*log (p i)+(1-p i)*log (1-p i))
    B-H=(∑ S,P S*log (P S/Q S)) ∧ H ≤ B ∧ (H=B ↔ P=Q) := by
  classical
  intro P p Q H B
  have ps : ∑ S,P S=1 := (expect_sq_eq_sum_boolFourierCoeff_sq f).symm.trans unit
  have pp S : 0 ≤ P S := sq_nonneg _
  have qp S : 0<Q S := mul_pos (prod_pos fun i _ => (int i).1)
    (prod_pos fun i _ => sub_pos.mpr (int i).2)
  have qs : ∑ S,Q S=1 := by
    dsimp only [Q]; rw [←powerset_univ (α := Fin n),←prod_add]; simp
  have marginal i : (∑ S : Finset (Fin n) with i∈S,P S)=p i := (boolInfluence_eq_sum_sq f i).symm
  have comp i : (∑ S : Finset (Fin n) with i∉S,P S)=1-p i := by
    have e := sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => i∈S) P
    rw [ps,marginal] at e; linarith
  have logQ S : log (Q S)=∑ i,(if i∈S then log (p i) else log (1-p i)) := by
    dsimp only [Q]; rw [log_mul (prod_pos (fun i _ => (int i).1)).ne'
      (prod_pos (fun i _ => sub_pos.mpr (int i).2)).ne',log_prod (fun i _ => (int i).1.ne'),
      log_prod (fun i _ => (sub_pos.mpr (int i).2).ne')]
    rw [sum_ite]; simp [←sdiff_eq_filter,p]
  have cross : ∑ S,P S*log (Q S)= -B := by
    simp_rw [logQ,mul_sum]; rw [sum_comm]; dsimp only [B]; rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i _; simp_rw [mul_ite]; rw [sum_ite,←sum_mul,←sum_mul,marginal,comp,neg_neg]
  have gap : B-H=∑ S,P S*log (P S/Q S) := by
    have e S : P S*log (P S/Q S)=P S*log (P S)-P S*log (Q S) := by
      by_cases z : P S=0
      · simp [z]
      · rw [log_div z (qp S).ne']; ring
    simp_rw [e,sum_sub_distrib,cross]; dsimp only [H]; ring
  let G := fun S => P S*log (P S/Q S)-P S+Q S
  have nn S : 0 ≤ G S ∧ (G S=0 ↔ P S=Q S) := by
    by_cases z : P S=0
    · simp [G,z,(qp S).le,(qp S).ne',(qp S).ne]
    have pos := lt_of_le_of_ne (pp S) (Ne.symm z)
    have eq : P S*(Q S/P S-1)=Q S-P S := by field_simp
    have base := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (qp S) pos)) pos.le
    rw [eq,log_div (qp S).ne' z] at base; dsimp only [G]; rw [log_div z (qp S).ne']
    refine ⟨by linarith only [base],⟨?_,fun e => by rw [e]; ring⟩⟩
    intro hz; by_contra ne
    have lt := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos (qp S) pos)
      (fun e => ne ((div_eq_one_iff_eq z).mp e).symm)) pos
    rw [eq,log_div (qp S).ne' z] at lt; linarith only [hz,lt]
  have diff : B-H=∑ S,G S := by
    dsimp only [G]; rw [sum_add_distrib,sum_sub_distrib,ps,qs,←gap]; ring
  refine ⟨gap,by linarith only [diff,sum_nonneg (s := univ) fun S _ => (nn S).1],?_⟩
  have eq : H=B ↔ (∑ S,G S)=0 := by rw [←diff]; constructor <;> intro e <;> linarith
  rw [eq,sum_eq_zero_iff_of_nonneg fun S _ => (nn S).1]
  exact ⟨fun h => funext fun S => (nn S).2.mp (h S (mem_univ _)),
    fun h S _ => (nn S).2.mpr (congrFun h S)⟩

end BooleanCube

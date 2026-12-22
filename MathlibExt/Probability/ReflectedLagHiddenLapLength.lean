/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Identifying a ring from reflected lag readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan discusses following a walk around a graph. Here an edge-to-edge signal adds
the surviving contributions of two opposite routes; the ring length is not reported.
-/

@[expose] public section
namespace MathlibExt.Probability.ReflectedLagHiddenLapLength

/-- **Four successive readings of a signal arriving by both routes around a ring.**
The circumference is $n+4$. Each traversed edge multiplies the signal by
$q$. At lag $j$ the two paths have lengths $j$ and $n+4-j$. Add their
survivals, multiply by one gain and add one floor. Only lags zero through
three are read, in this order, and the floor is not required to be positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan uses successive edges of a walk. This ring model sums two prescribed
decaying routes, including the full lap accompanying the zero-length path. -/
noncomputable def panel (n : ℕ) (q g f : ℝ) :=
  let t := q^(n+1)
  (f+g*(1+t*q^3), f+g*(q+t*q^2), f+g*(q^2+t*q), f+g*(q^3+t))

private theorem decay {q Q g G t T : ℝ} (pq : q ∈ Set.Ioo (0 : ℝ) 1) (pQ : Q ∈ Set.Ioo (0 : ℝ) 1)
    (pg : 0 < g) (pt : t < 1)
    (a : g * (1 - q) * (1 - t * q ^ 2) = G * (1 - Q) * (1 - T * Q ^ 2))
    (b : g * (1 - q) * q * (1 - t) = G * (1 - Q) * Q * (1 - T))
    (c : g * (1 - q) * (q ^ 2 - t) = G * (1 - Q) * (Q ^ 2 - T)) : q = Q := by
  let y := g*(1-q)*q*(1-t)
  have py : 0<y := mul_pos (mul_pos (mul_pos pg (sub_pos.mpr pq.2)) pq.1) (sub_pos.mpr pt)
  have prod : y*((q-Q)*(q*Q-1))=0 := by
    dsimp only [y]; linear_combination q*Q*a-q*(1+Q^2)*b+q*Q*c
  have lt : q*Q<1 := (mul_lt_of_lt_one_right pq.1 pQ.2).trans pq.2
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left
      py.ne')).resolve_right (sub_ne_zero.mpr lt.ne))

/-- **Four lag readings identify the lap; the same three can fit every lap length.**
Compare two integer circumferences of at least four, each with decay strictly
between zero and one, positive gain and arbitrary real floor. Matching all
four readings is equivalent to agreement of every parameter. In contrast,
for each such circumference there are admissible parameters producing the
same first three values $0,-1,-9/8$. No unreported upper bound on length
or known gain is used in either assertion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan motivates graph walks. Hidden lap length and simultaneous gain and floor
calibration are extra features of these route measurements. -/
theorem identify (n m : ℕ) (q Q g G f F : ℝ) (pq : q ∈ Set.Ioo (0 : ℝ) 1)
    (pQ : Q ∈ Set.Ioo (0 : ℝ) 1) (pg : 0 < g) (pG : 0 < G) :
    (panel n q g f=panel m Q G F ↔ n=m ∧ q=Q ∧ g=G ∧ f=F) ∧
      ∀ k : ℕ, ∃ r∈Set.Ioo (0:ℝ) 1,∃ h>0,∃ z : ℝ,let P := panel k r h z
        P.1=0 ∧ P.2.1= -1 ∧ P.2.2.1= -9/8 := by
  constructor
  · constructor
    · intro eq; let t := q^(n+1); let T := Q^(m+1)
      change (_,_,_,_)=(_,_,_,_) at eq; simp only [Prod.mk.injEq] at eq
      obtain ⟨a,b,c,d⟩ := eq
      have l : g*(1-q)*(1-t*q^2)=G*(1-Q)*(1-T*Q^2) := by dsimp [t,T]; linear_combination a-b
      have j : g*(1-q)*q*(1-t)=G*(1-Q)*Q*(1-T) := by dsimp [t,T]; linear_combination b-c
      have e : g*(1-q)*(q^2-t)=G*(1-Q)*(Q^2-T) := by dsimp [t,T]; linear_combination c-d
      have pt : t<1 := pow_lt_one₀ pq.1.le pq.2 (Nat.succ_ne_zero _)
      have qq := decay pq pQ pg pt l j e; subst Q
      have k1 : (g-G)*(1-q)*(1-q^2)=0 := by
        apply mul_left_cancel₀ pq.1.ne'; linear_combination q*l-q^2*j
      have nz := sub_pos.mpr (pow_lt_one₀ pq.1.le pq.2 (by decide : 2≠0))
      have gg := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp k1).resolve_right
          nz.ne')).resolve_right (sub_pos.mpr pq.2).ne')
      subst G
      have tt : t=T := by
        have := mul_left_cancel₀ (mul_pos (mul_pos pG (sub_pos.mpr pq.2)) pq.1).ne' j
        linarith
      have nm : n=m := by
        rcases lt_trichotomy n m with h|h|h
        · exact False.elim ((pow_lt_pow_right_of_lt_one₀ pq.1 pq.2 (Nat.succ_lt_succ h)).ne tt.symm)
        · exact h
        · exact False.elim ((pow_lt_pow_right_of_lt_one₀ pq.1 pq.2 (Nat.succ_lt_succ h)).ne tt)
      subst m; exact ⟨rfl,rfl,rfl,by linarith only [a]⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl
  · intro k; let W := fun r : ℝ ↦ 8*r*(1-r^(k+1))-(1-r^(k+1)*r^2)
    have left : W 0<0 := by simp [W]
    have v : (1/2:ℝ)^(k+1)≤1/2 := by
      rw [pow_succ]
      nlinarith only [pow_le_one₀ (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (n:=k)]
    have right : 0<W (1/2) := by dsimp [W]; linarith only [v]
    have cont : Continuous W := by unfold W; fun_prop
    obtain ⟨r,hr,z⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/2) cont.continuousOn (show
        (0:ℝ)∈Set.Icc (W 0) (W (1/2)) from ⟨left.le,right.le⟩)
    have p : r∈Set.Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hr.1 (fun eq ↦ left.ne (eq ▸ z)),by linarith
        only [hr.2]⟩
    let t := r^(k+1); let den := (1-r)*(1-t*r^2)
    have pt : t<1 := pow_lt_one₀ p.1.le p.2 (Nat.succ_ne_zero _)
    have good : 0<den := mul_pos (sub_pos.mpr p.2) (sub_pos.mpr ((mul_le_of_le_one_right
        (pow_nonneg p.1.le _) (pow_le_one₀ p.1.le p.2.le)).trans_lt pt))
    refine ⟨r,p,den⁻¹,inv_pos.mpr good,-den⁻¹*(1+t*r^3),?_⟩
    change 8*r*(1-t)-(1-t*r^2)=0 at z; dsimp only [panel]
    change -den⁻¹*(1+t*r^3)+den⁻¹*(1+t*r^3)=0 ∧ -den⁻¹*(1+t*r^3)+den⁻¹*(r+t*r^2)= -1 ∧
        -den⁻¹*(1+t*r^3)+den⁻¹*(r^2+t*r)= -9/8
    field_simp [good.ne']; dsimp only [den]; ring_nf; simp only [true_and]
    linear_combination (r-1)*z

end MathlibExt.Probability.ReflectedLagHiddenLapLength

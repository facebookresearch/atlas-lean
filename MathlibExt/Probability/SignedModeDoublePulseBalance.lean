/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# An opposite-sign obstruction to balanced return schedules

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), published December 2012 version,
§2.4.2–2.4.3, pp. 36–40. Vadhan analyzes walk eigenvalues. The two marked transitions and
universal test over strictly positive pulse kernels are added here.
-/

@[expose] public section
namespace MathlibExt.Probability.SignedModeDoublePulseBalance
open Finset

/-- **Two-pulse mode sum over a supplied family of modes.**
The mode indexed by $i$ has values $f_i(x)$ and rate $r_i$. A kernel $K$ acts on states.
Its $(i,j)$ coefficient in these coordinates is $B_{ij}=\sum_x f_i(x)\sum_y K(x,y)f_j(y)$.
For gaps $u,v$ this is the sum $\sum_{i,j}r_i^u r_j^v B_{ij}B_{ji}$ of the closed two-mode
contributions.

Read as a walk, with $f$ and $r$ the full nonconstant eigensystem of a symmetric walk $W$
and $K$ a symmetric stochastic pulse, this sum is the return trace $\mathrm{tr}(W^uKW^vK)$
minus the stationary contribution one. That identity is not proved here; the definition is
the mode sum itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), published December 2012 version,
§2.4.2–2.4.3, pp. 36–40. Vadhan uses a walk's spectrum to measure its action on modes. The trace
here records two extra occurrences of the same state-space transition. -/
noncomputable def trace {X I : Type*} [Fintype X] [Fintype I] (f : I → X → ℝ)
    (r : I → ℝ) (K : X → X → ℝ) (u v : ℕ) :=
  let B := fun i j ↦ ∑ x,f i x*(∑ y,K x y*f j y)
  ∑ i,∑ j,r i^u*r j^v*B i j*B j i

/-- **A positive stochastic pulse can witness every adverse pair of signed modes.**
On a finite nonempty state space take a finite family of real orthonormal modes,
all of mean zero under uniform weights (orthonormality uses counting measure).
Specify real decay factors and a nonnegative gap $m$. Among the two gap choices
$(m,m+2)$ and $(m+1,m+1)$, the latter gives no larger value of the mode sum `trace` for
*every* strictly positive symmetric row-stochastic pulse exactly when $m$ is even or
no two supplied decay factors have opposite nonzero signs. No separation of repeated
eigenvalues is assumed, and the algebra needs no bounds on the rates. Read as a walk, the
supplied modes and rates come from the unpulsed symmetric walk and `trace` is its return
trace minus one; the theorem proves the statement for the mode sum, not that identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), published December 2012 version,
§2.4.2–2.4.3, pp. 36–40. Vadhan uses spectral coordinates for graph walks. The universal
comparison below quantifies over strictly positive pulses on the original states, not arbitrary
matrices of mode coefficients. -/
theorem criterion {X I : Type*} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (f : I → X → ℝ) (r : I → ℝ) (m : ℕ) (center : ∀ i, (∑ x, f i x) = 0)
    (orth : ∀ i j, (∑ x, f i x * f j x) = (if i = j then 1 else 0)) :
    (∀ K : X → X → ℝ,(∀ x y,0<K x y ∧ K x y=K y x) → (∀ x,(∑ y,K x y)=1) →
      trace f r K (m+1) (m+1)≤trace f r K m (m+2)) ↔ Even m ∨ ∀ i j,0≤r i*r j := by
  classical
  let elem := fun (K : X → X → ℝ) i j ↦ ∑ x,f i x*(∑ y,K x y*f j y)
  let w := fun i j ↦ (r i*r j)^m*(r i-r j)^2
  have balance K (symm : ∀ x y,K x y=K y x) :
      2*(trace f r K m (m+2)-trace f r K (m+1) (m+1))=∑ i,∑ j,w i j*(elem K i j)^2 := by
    have sym i j : elem K i j=elem K j i := by
      dsimp only [elem]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _; rw [symm y x]; ring
    let d := fun i j ↦ (r i^m*r j^(m+2)-r i^(m+1)*r j^(m+1))*elem K i j*elem K j i
    have tr : trace f r K m (m+2)-trace f r K (m+1) (m+1)=∑ i,∑ j,d i j := by
      dsimp only [trace,elem,d]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _
      rw [←sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
    rw [tr,two_mul]; conv_lhs => rhs; rw [sum_comm]
    rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; rw [←sum_add_distrib]
    apply sum_congr rfl; intro j _; dsimp only [w,d]
    rw [sym j i,mul_pow,pow_add,pow_succ,pow_succ]; ring
  constructor
  · intro all; by_contra! bad; obtain ⟨notEven,i,j,neg⟩ := bad
    have ij : i≠j := by intro e; subst j; nlinarith only [neg,sq_nonneg (r i)]
    have diff : r i≠r j := by intro e; rw [e] at neg; nlinarith only [neg,sq_nonneg (r j)]
    have mw : w i j<0 :=
      mul_neg_of_neg_of_pos (notEven.pow_neg neg) (sq_pos_of_ne_zero (sub_ne_zero.mpr diff))
    let c := (Fintype.card X : ℝ)⁻¹; let e := c/4
    have pc : 0<c := inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α:=X))
    have pe : 0<e := by dsimp [e]; linarith
    let K := fun x y ↦ c+e*(f i x*f j y+f j x*f i y)
    have act k x : (∑ y,K x y*f k y)=
        e*(f i x*(if j=k then 1 else 0)+f j x*(if i=k then 1 else 0)) := by
      have term y : K x y*f k y=c*f k y+e*(f i x*(f j y*f k y)+f j x*(f i y*f k y)) := by
        dsimp [K]; ring
      simp only [term,sum_add_distrib,←mul_sum,sum_add_distrib,←mul_sum,orth,center,
        mul_zero,zero_add]
    have mat a b : elem K a b=e*((if a=i then 1 else 0)*(if j=b then 1 else 0)+
        (if a=j then 1 else 0)*(if i=b then 1 else 0)) := by
      dsimp only [elem]; simp only [act]
      have term x : f a x*(e*(f i x*(if j=b then 1 else 0)+f j x*(if i=b then 1 else 0)))=
          e*((f a x*f i x)*(if j=b then 1 else 0)+(f a x*f j x)*(if i=b then 1 else 0)) := by ring
      simp only [term,←mul_sum,sum_add_distrib,←sum_mul,orth]
    have sy x y : K x y=K y x := by dsimp [K]; ring
    have bound k x : |f k x|≤1 := by
      have h := single_le_sum (s:=(univ:Finset X)) (f:=fun y ↦ f k y*f k y)
        (fun y _ ↦ mul_self_nonneg _) (mem_univ x)
      rw [orth,ite_eq_left rfl] at h; exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    have kp x y : 0<K x y := by
      have prod a b : -1≤f a x*f b y := by
        have h := mul_le_mul (bound a x) (bound b y) (abs_nonneg _) zero_le_one
        rw [←abs_mul,one_mul] at h; exact (abs_le.mp h).1
      dsimp [K,e]
      nlinarith only [pc,mul_le_mul_of_nonneg_left (prod i j) pc.le,
        mul_le_mul_of_nonneg_left (prod j i) pc.le]
    have row x : (∑ y,K x y)=1 := by
      dsimp [K]; simp only [sum_add_distrib,←mul_sum,sum_add_distrib,←mul_sum,center,mul_zero,
        add_zero,sum_const,card_univ,nsmul_eq_mul,c]; exact mul_inv_cancel₀ (by positivity)
    have adverse a : (∑ b,w a b*(elem K a b)^2)=
        if a=i then w i j*e^2 else if a=j then w j i*e^2 else 0 := by
      simp only [mat]; by_cases ai : a=i
      · subst a; simp [ij,eq_comm]
      · by_cases aj : a=j
        · subst a; simp [Ne.symm ij,eq_comm]
        · simp [ai,aj]
    have same : w j i=w i j := by dsimp [w]; rw [mul_comm (r j)]; ring
    have h := balance K sy; simp only [adverse,same] at h
    have ss : (∑ a,if a=i then w i j*e^2 else if a=j then w i j*e^2 else 0)=2*(w i j*e^2) := by
      have t a : (if a=i then w i j*e^2 else if a=j then w i j*e^2 else 0)=
          (if a=i then w i j*e^2 else 0)+(if a=j then w i j*e^2 else 0) := by
        split_ifs <;> simp_all
      simp only [t,sum_add_distrib]; simp [two_mul]
    rw [ss] at h
    have non := all K (fun x y ↦ ⟨kp x y,sy x y⟩) row
    linarith only [h,non,mul_neg_of_neg_of_pos mw (sq_pos_of_pos pe)]
  · intro good K ok _; have h := balance K (fun x y ↦ (ok x y).2)
    have nn i j : 0≤(r i*r j)^m := good.elim (fun e ↦ e.pow_nonneg _) (fun e ↦ pow_nonneg (e i j) _)
    have term (i j : I) : 0 ≤ w i j*(elem K i j)^2 :=
      mul_nonneg (mul_nonneg (nn i j) (sq_nonneg _)) (sq_nonneg _)
    have pos := sum_nonneg (s:=(univ:Finset I))
      (fun i _ ↦ sum_nonneg (s:=univ) (fun j _ ↦ term i j))
    change 0≤∑ i,∑ j,w i j*(elem K i j)^2 at pos; linarith only [h,pos]

end MathlibExt.Probability.SignedModeDoublePulseBalance

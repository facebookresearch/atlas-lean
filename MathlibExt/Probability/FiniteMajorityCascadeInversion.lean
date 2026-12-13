/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite terminal-read inversion for noisy majority cascades

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan describes independent repetition and
majority decisions. The ordered finite-depth inverse with unknown stage reliabilities is derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.FiniteMajorityCascadeInversion
open Polynomial Finset

/-- **Polynomial response of a noisy ternary-majority cascade.** A list records
stages from the outermost back to the input. Empty means the identity sign channel.
On three independent signs of common mean $u$ majority has mean $(3u-u^3)/2$; the
stage reliability multiplies this mean. The resulting polynomial gives the final
response as a function of the original sign bias.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan describes majority voting on
independent repetitions. The finite cascade with a separate attenuation at each stage is defined
here. -/
noncomputable def cascade : List ℝ → ℝ[X]
  | [] => X
  | a::L => C (a/2)*(C 3*cascade L-(cascade L)^3)

/-- **Terminal response alone determines all positive stage reliabilities in order.**
Compare two finite lists of strictly positive gains (for sign-noise probabilities,
restrict them further to at most one). At more distinct real inputs than three to
the longer depth, equality of the final responses forces identical ordered lists.
No intermediate bias observations or external depth measurement are assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan uses independent majority
repetitions for amplification. This polynomial response inverse for a finite gain cascade is
derived here. -/
theorem identify (L M : List ℝ) (S : Finset ℝ) (posL : ∀ a ∈ L, 0 < a)
    (posM : ∀ a ∈ M, 0 < a)
    (room : 3 ^ max L.length M.length < S.card) :
    (∀ x∈S,(cascade L).eval x=(cascade M).eval x) ↔ L=M := by
  classical
  let gate := fun (a : ℝ) (P : ℝ[X]) ↦ C (a/2)*(C 3*P-P^3)
  have dg a P (pa : 0<a) (d : 0<P.natDegree) : (gate a P).natDegree=3*P.natDegree := by
    dsimp [gate]
    rw [natDegree_C_mul (by positivity),natDegree_sub_eq_right_of_natDegree_lt,natDegree_pow]
    rw [natDegree_C_mul (by norm_num : (3:ℝ)≠0),natDegree_pow]; omega
  have depth (l : List ℝ) (p : ∀ a∈l,0<a) : (cascade l).natDegree=3^l.length := by
    induction l with
    | nil => simp [cascade]
    | cons a l ih =>
      have de := ih (fun a h ↦ p a (by simp [h]))
      rw [show cascade (a::l)=gate a (cascade l) from rfl,
        dg _ _ (p _ (by simp)) (by rw [de]; positivity),de,List.length_cons,pow_succ,Nat.mul_comm]
  have strip a b P Q (pa : 0<a) (pb : 0<b) (pd : 0<P.natDegree) (qd : 0<Q.natDegree)
      (eq : gate a P=gate b Q) : a=b ∧ P=Q := by
    let d := P.natDegree; have qdeg : Q.natDegree=d := by
      have h := congrArg natDegree eq; rw [dg _ _ pa pd,dg _ _ pb qd] at h; dsimp [d]; omega
    have pz : P≠0 := by intro z; simp [z] at pd
    have qz : Q≠0 := by intro z; simp [z] at qd
    let p := P.leadingCoeff; let q := Q.leadingCoeff
    have np : p≠0 := leadingCoeff_ne_zero.mpr pz; have nq : q≠0 := leadingCoeff_ne_zero.mpr qz
    have lead (a : ℝ) (P : ℝ[X]) (n : P.natDegree=d) :
        (gate a P).coeff (3*d)= -(a/2)*P.leadingCoeff^3 := by
      have z : (C 3*P).coeff (3*d)=0 := coeff_eq_zero_of_natDegree_lt
        ((natDegree_C_mul_le ..).trans_lt (by dsimp [d] at *; omega))
      dsimp [gate]
      rw [coeff_C_mul,coeff_sub,z,show 3*d=(P^3).natDegree by rw [natDegree_pow,n],
        coeff_natDegree,leadingCoeff_pow]; ring
    let t := p/q; have tq : t*q=p := div_mul_cancel₀ _ nq
    have coef := congrArg (fun f : ℝ[X] ↦ f.coeff (3*d)) eq
    rw [lead _ _ rfl,lead _ _ qdeg] at coef; change -(a/2)*p^3= -(b/2)*q^3 at coef
    have scale : a*t^3=b := by
      apply mul_right_cancel₀ (pow_ne_zero 3 nq); rw [←tq] at coef
      linear_combination -2*coef
    have tp : 0<t := by
      by_contra! h; have z := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h
      nlinarith only [scale,pb,mul_nonpos_of_nonneg_of_nonpos pa.le z]
    let T := C t*Q
    have td : T.natDegree=d := by rw [show T=C t*Q from rfl,natDegree_C_mul tp.ne',qdeg]
    have tl : T.coeff d=p := by
      rw [show T=C t*Q from rfl,coeff_C_mul,←qdeg,coeff_natDegree]; exact tq
    have same : P=T := by
      by_contra ne; let D := P-T; let V := P*P+P*T+T*T
      have M (f g : ℝ[X]) (df : f.natDegree≤d) (dg : g.natDegree≤d) :=
        coeff_mul_add_eq_of_natDegree_le df dg
      have vv : V.coeff (d+d)=p*p+p*p+p*p := by
        dsimp only [V]; rw [coeff_add,coeff_add,M P P le_rfl le_rfl,M P T le_rfl td.le,
          M T T td.le td.le,tl,show P.coeff d=p from coeff_natDegree]
      have nz : V≠0 := by intro h; rw [h,coeff_zero] at vv; nlinarith only [vv,sq_pos_of_ne_zero np]
      have big : d+d≤V.natDegree :=
        le_natDegree_of_ne_zero (by rw [vv]; nlinarith only [sq_pos_of_ne_zero np])
      have ident : D*V=C 3*(P-C (t^3)*Q) := by
        apply mul_left_cancel₀ (show C (a/2)≠(0:ℝ[X]) by simpa using (show a/2≠0 by positivity))
        dsimp only [gate] at eq; rw [←scale] at eq; dsimp only [D,V,T]; simp only [C_pow]
        have cg : C (a*t^3/2)=(C (a/2):ℝ[X])*(C t)^3 := by rw [←C_pow,←C_mul]; congr 1; ring
        rw [cg] at eq; linear_combination -eq
      have small : (D*V).natDegree≤d := by
        rw [ident]; apply (natDegree_C_mul_le ..).trans
        exact (natDegree_sub_le ..).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans qdeg.le))
      rw [natDegree_mul (sub_ne_zero.mpr ne) nz] at small; change 0<d at pd; omega
    have linear : C (t-t^3)*Q=0 := by
      dsimp only [gate] at eq; rw [same,←scale] at eq; dsimp only [T] at eq
      have cg : C (a*t^3/2)=(C (a/2):ℝ[X])*(C t)^3 := by rw [←C_pow,←C_mul]; congr 1; ring
      rw [cg] at eq; rw [C_sub,C_pow]
      apply mul_left_cancel₀ (show C (a/2)*C 3≠(0:ℝ[X]) by
        simp only [ne_eq,mul_eq_zero,map_eq_zero,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false]
        positivity)
      linear_combination eq
    have e := (mul_eq_zero.mp linear).resolve_right qz; rw [C_eq_zero] at e
    have t1 : t=1 := by
      have h : t*(t+1)*(t-1)=0 := by linear_combination -e
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
    rw [t1] at scale; exact ⟨by simpa using scale,by simpa [T,t1] using same⟩
  constructor
  · intro obs; have eq : cascade L=cascade M := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:ℝ)) Subtype.val_injective
        (fun i ↦ obs _ i.2)
      rw [Fintype.card_coe,depth _ posL,depth _ posM]
      exact lt_of_le_of_lt (max_le (Nat.pow_le_pow_right (by decide) (le_max_left ..))
        (Nat.pow_le_pow_right (by decide) (le_max_right ..))) room
    clear obs room; induction L generalizing M with
    | nil =>
      cases M with
      | nil => rfl
      | cons b m =>
        have h := congrArg natDegree eq; rw [depth _ posL,depth _ posM] at h
        simp [pow_succ] at h; omega
    | cons a l ih =>
      cases M with
      | nil =>
        have h := congrArg natDegree eq; rw [depth _ posL,depth _ posM] at h; simp [pow_succ] at h
      | cons b m =>
        have pl j (h : j∈l) := posL j (by simp [h]); have pm j (h : j∈m) := posM j (by simp [h])
        have h := strip a b (cascade l) (cascade m) (posL _ (by simp)) (posM _ (by simp))
          (by rw [depth _ pl]; positivity) (by rw [depth _ pm]; positivity) eq
        rw [h.1,ih m pl pm h.2]
  · rintro rfl _ _; rfl

end MathlibExt.Probability.FiniteMajorityCascadeInversion

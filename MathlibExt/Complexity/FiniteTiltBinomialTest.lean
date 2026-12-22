/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial Set

/-- **Finite tilt readings distinguish a binomial mass polynomial by its variance.**
For a count generating polynomial $P$ of degree $N\ge2$, tilting the masses by $x^j$
gives mean $m=xP'/P$ and variance $v=x^2P''/P+m-m^2$. Assume $P(0),P'(0)>0$ and
$P,P'$ are positive on the positive axis, as for a law with positive masses throughout.
The identity $v=m(1-m/N)$ on $2N-1$ distinct positive tilts already forces
$P=P(0)(1+bx)^N$, with $b=P'(0)/(NP(0))$. Conversely this form passes every probe.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. A finite-probe test characterizing an unknown count law via its tilted
variance is proved here. -/
theorem finite_tilt_binomial_test (N : ℕ) (hN : 2 ≤ N) (P : ℝ[X]) (deg : P.natDegree = N)
    (p0 : 0 < P.eval 0) (d0 : 0 < P.derivative.eval 0) (pP : ∀ x > 0, 0 < P.eval x)
    (pD : ∀ x > 0, 0 < P.derivative.eval x) (S : Finset ℝ) (pos : ∀ x ∈ S, 0 < x)
    (many : 2 * N ≤ S.card + 1) :
    let b := P.derivative.eval 0/(N*P.eval 0)
    let m := fun x => x*P.derivative.eval x/P.eval x
    let v := fun x => x^2*P.derivative.derivative.eval x/P.eval x+m x-(m x)^2
    (∀ x∈S,v x=m x*(1-m x/N)) ↔ P=C (P.eval 0)*(1+C b*X)^N := by
  classical
  intro b m v; have npos : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have pb : 0<b := div_pos d0 (mul_pos npos p0)
  let D := P.derivative
  let W := C (N:ℝ)*P*D.derivative-C ((N:ℝ)-1)*D^2
  have test x (px : 0<x) : v x=m x*(1-m x/N) ↔ W.eval x=0 := by
    dsimp only [v,m,W,D]; simp only [eval_sub,eval_mul,eval_C,eval_pow]
    field_simp [(pP x px).ne',npos.ne',px.ne']; constructor <;> intro h
    · apply mul_left_cancel₀ px.ne'; linear_combination h
    · linear_combination x*h
  constructor
  · intro probes
    have w0 : W=0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun x hx => (test x
        (pos x hx)).mp (probes x hx))
      have d1 : D.natDegree=N-1 := by simp [D,natDegree_derivative,deg]
      have d2 : D.derivative.natDegree=N-2 := by rw [natDegree_derivative,d1]; omega
      dsimp only [W]; apply lt_of_le_of_lt (natDegree_sub_le ..); apply max_lt
      · apply lt_of_le_of_lt (natDegree_mul_le_of_le (natDegree_C_mul_le ..) le_rfl); rw [deg,d2]
        omega
      · apply lt_of_le_of_lt (natDegree_C_mul_le ..); apply lt_of_le_of_lt natDegree_pow_le
        rw [d1]; omega
    have eq x : (N:ℝ)*P.eval x*D.derivative.eval x=((N:ℝ)-1)*(D.eval x)^2 := by
      have h := congrArg (Polynomial.eval x) w0; simpa [W,sub_eq_zero] using h
    let H := fun x => (N:ℝ)*P.eval x/D.eval x-x
    have der x (px : 0<x) : HasDerivAt H 0 x := by
      have h := (((P.hasDerivAt x).const_mul (N:ℝ)).div (D.hasDerivAt x)
        (pD x px).ne').sub (hasDerivAt_id x)
      convert h using 1
      · funext t; rfl
      · dsimp only [D,id_eq]; field_simp [(pD x px).ne']; linear_combination eq x
    have linear : C (N:ℝ)*P=(X+C (H 1))*D := by
      apply eq_of_infinite_eval_eq; apply (Set.Ioi_infinite (0:ℝ)).mono; intro x hx
      have e := IsOpen.is_const_of_deriv_eq_zero (s := Ioi (0:ℝ)) isOpen_Ioi isPreconnected_Ioi
        (fun x hx => (der x hx).differentiableAt.differentiableWithinAt) (fun x hx =>
          (der x hx).deriv)
        (show 1∈Ioi (0:ℝ) from zero_lt_one) hx
      change (C (N:ℝ)*P).eval x=((X+C (H 1))*D).eval x
      simp only [eval_mul,eval_C,eval_add,eval_X]; rw [e]; dsimp only [H]
      field_simp [show D.eval x≠0 from (pD x hx).ne']; ring
    have t0 := congrArg (Polynomial.eval 0) linear
    simp only [eval_mul,eval_add,eval_X,eval_C,zero_add] at t0
    have mulb : b*H 1=1 := by dsimp only [b]; field_simp [npos.ne',p0.ne']; linarith only [t0]
    let Q : ℝ[X] := (1+C b*X)^N
    have qv x : Q.eval x=(1+b*x)^N := by simp [Q]
    have qpos x (px : 0<x) : 0<Q.eval x := qv x ▸ pow_pos (by positivity) _
    have qd : (1+C b*X)*Q.derivative=C ((N:ℝ)*b)*Q := by
      dsimp only [Q]; rw [derivative_pow]
      simp only [derivative_add,derivative_one,derivative_C_mul,derivative_X,zero_add,mul_one]
      have pow : (1+C b*X)^N=(1+C b*X)^(N-1)*(1+C b*X) := by rw [←pow_succ]; congr 1; omega
      rw [pow]; simp [C_mul]; ring
    have wr : P.derivative*Q=Q.derivative*P := by
      have nz : (X+C (H 1) : ℝ[X])≠0 := by
        intro z; have h := congrArg (fun t : ℝ[X] => t.coeff 1) z; simp at h
      apply mul_left_cancel₀ nz
      have lineQ : (X+C (H 1))*Q.derivative=C (N:ℝ)*Q := by
        have eq : C b*(X+C (H 1))=1+C b*X := by rw [mul_add,←C_mul,mulb,map_one]; ring
        apply mul_left_cancel₀ (C_ne_zero.mpr pb.ne'); rw [C_mul] at qd
        linear_combination qd+Q.derivative*eq
      linear_combination -Q*linear-P*lineQ
    let f := fun x => P.eval x/Q.eval x
    have df x (px : 0<x) : HasDerivAt f 0 x := by
      have e := congrArg (Polynomial.eval x) wr; simp only [eval_mul] at e
      convert (P.hasDerivAt x).div (Q.hasDerivAt x) (qpos x px).ne' using 1
      rw [show P.derivative.eval x*Q.eval x-P.eval x*Q.derivative.eval x=0 by
        linarith only [e],zero_div]
    have prop : P=C (f 1)*Q := by
      apply eq_of_infinite_eval_eq; apply (Set.Ioi_infinite (0:ℝ)).mono; intro x hx
      have h := IsOpen.is_const_of_deriv_eq_zero (s := Ioi (0:ℝ)) isOpen_Ioi isPreconnected_Ioi
        (fun x hx => (df x hx).differentiableAt.differentiableWithinAt) (fun x hx =>
          (df x hx).deriv)
        hx (show 1∈Ioi (0:ℝ) from zero_lt_one)
      simp only [eval_mul,eval_C]; exact (div_eq_iff (qpos x hx).ne').mp h
    have z := congrArg (Polynomial.eval 0) prop
    simp only [eval_mul,eval_C,qv,mul_zero,add_zero,one_pow,mul_one] at z
    rw [←z] at prop; exact prop
  · intro form x hx; apply (test x (pos x hx)).mpr
    -- Differentiate the binomial power twice before comparing the polynomial values.
    let U : ℝ[X] := 1+C b*X
    have dU : U.derivative=C b := by simp [U]
    let A := P.eval 0; let k := N-2; have nk : N=k+2 := by dsimp [k]; omega
    have h : P=C A*(U^k*U*U) := by calc
      P=C A*U^N := form
      _=_ := by rw [nk,pow_succ,pow_succ]
    have h' : D=C A*(C (N:ℝ)*U^(k+1)*C b) := by
      dsimp only [D]; conv_lhs => rw [form,derivative_C_mul,derivative_pow,dU]
      rw [show N-1=k+1 by omega]
    have h'' : D.derivative=C A*(C (N:ℝ)*C ((k+1:ℕ):ℝ)*U^k*C b*C b) := by
      rw [h',derivative_C_mul,derivative_mul,derivative_C, mul_zero,add_zero,
        derivative_C_mul,derivative_pow,dU]
      simp only [Nat.add_sub_cancel,C_eq_natCast]; push_cast; ring
    dsimp only [W]; rw [h'',h']; simp only [eval_sub,eval_mul,eval_pow,eval_C]
    have val : P.eval x=A*(U.eval x)^k*U.eval x*U.eval x := by
      conv_lhs => rw [h]
      simp only [eval_mul,eval_pow,eval_C]; ring
    rw [val,pow_succ,nk]; push_cast; ring

end MathlibExt.Probability

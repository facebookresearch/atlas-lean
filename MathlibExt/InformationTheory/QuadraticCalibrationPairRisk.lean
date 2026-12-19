/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def B (p : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  Nat.rec (fun g : ℕ → ℝ => g 0) (fun _ e g => (1-p)*e g+p*e (fun j => g (j+1))) n f

private noncomputable def fall (k : ℕ) (x : ℝ) : ℝ := Nat.rec 1 (fun j a => a*(x-j)) k

private theorem Badd p n (f g : ℕ → ℝ) : B p n (fun j => f j+g j)=B p n f+B p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change (1-p)*B p n _+p*B p n _=_
    rw [ih f g,ih (fun j => f (j+1)) (fun j => g (j+1))]
    dsimp only [B,Nat.rec]; ring

private theorem Bmul p n a (f : ℕ → ℝ) : B p n (fun j => a*f j)=a*B p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change (1-p)*B p n _+p*B p n _=_
    rw [ih f,ih (fun j => f (j+1))]; dsimp only [B,Nat.rec]; ring

private theorem Bconst p n (a : ℝ) : B p n (fun _ => a)=a := by
  induction n with
  | zero => rfl
  | succ n ih => change (1-p)*B p n (fun _ => a)+p*B p n (fun _ => a)=_; rw [ih]; ring

private theorem nextFall k x : fall (k+1) (x+1)=fall (k+1) x+(k+1:ℕ)*fall k x := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    change fall (k+1) (x+1)*_=fall (k+1) x*_+_*fall (k+1) x
    rw [ih]; change (fall k x*(x-k)+(k+1:ℕ)*fall k x)*_=_
    dsimp only [fall,Nat.rec]; push_cast; ring

private theorem moments p n k : B p n (fun j => fall k j)=fall k n*p^k := by
  induction n generalizing k with
  | zero => cases k with
    | zero => simp [B,fall]
    | succ k =>
      have z : ∀ k,fall (k+1) 0=0 := by
        intro j; induction j with
        | zero => simp [fall]
        | succ j ih => change fall (j+1) 0*_=0; rw [ih,zero_mul]
      simp [B,z]
  | succ n ih => cases k with
    | zero => exact (Bconst p (n+1) 1).trans (by simp [fall])
    | succ k =>
      change (1-p)*B p n _+p*B p n _=_
      have eq (j : ℕ) : fall (k+1) (j+1:ℕ)=fall (k+1) j+(k+1:ℕ)*fall k j := by
        simpa only [Nat.cast_add,Nat.cast_one] using nextFall k (j:ℝ)
      simp_rw [eq,Badd,Bmul,ih]; push_cast; rw [pow_succ]; ring

/-- **Unbiased squared calibration error in a repeated forecast bin.**
For $N=n+2$ independent binary outcomes of common success probability $p$, compare a
forecast $a$ with the unknown $p$. The ordered-pair score is the average product of two
distinct forecast residuals. It estimates $(p-a)^2$ without bias. Its mean squared error
is $4(p-a)^2p(1-p)/N+2p^2(1-p)^2/[N(N-1)]$. At perfect calibration the first term vanishes,
but a nondegenerate bin still has strictly positive risk.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, pp. 662–663 (estimation for independent binary trials).
Proved here: the pair score and its exact calibration risk.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem quadratic_calibration_pair_risk (n : ℕ) (p a : ℝ) :
    let N := (n:ℝ)+2
    let v := p*(1-p)
    let E : (ℕ → ℝ) → ℝ := Nat.rec (fun g : ℕ → ℝ => g 0)
      (fun _ e g => (1-p)*e g+p*e (fun j => g (j+1))) (n+2)
    let U := fun k : ℕ => (k:ℝ)*(k-1:ℝ)/(N*(N-1))-2*a*k/N+a^2
    E U=(p-a)^2 ∧ E (fun k => (U k-(p-a)^2)^2)=4*(p-a)^2*v/N+2*v^2/(N*(N-1)) := by
  intro N v E U; let A := 1/(N*(N-1)); let D := -2*a/N; let C := a^2-(p-a)^2
  have pn : 0<N := by dsimp [N]; positivity
  have qn : 0<N-1 := by dsimp [N]; have := Nat.cast_nonneg (α:=ℝ) n; linarith
  have f1 (y : ℝ) : fall 1 y=y := by change (1:ℝ)*(y-((0:ℕ):ℝ))=y; norm_num
  have f2 (y : ℝ) : fall 2 y=y*(y-1) := by change fall 1 y*(y-(1:ℕ))=_; rw [f1]; norm_num
  have f3 (y : ℝ) : fall 3 y=y*(y-1)*(y-2) := by change fall 2 y*(y-(2:ℕ))=_; rw [f2]; norm_num
  have f4 (y : ℝ) : fall 4 y=y*(y-1)*(y-2)*(y-3) := by
    change fall 3 y*(y-(3:ℕ))=_; rw [f3]; norm_num
  have mu k : U k=A*fall 2 k+D*fall 1 k+a^2 := by rw [f1,f2]; dsimp only [A,D,U]; ring
  have pt k : (U k-(p-a)^2)^2=A^2*fall 4 k+(4*A^2+2*A*D)*fall 3 k+
      (2*A^2+4*A*D+D^2+2*A*C)*fall 2 k+(D^2+2*D*C)*fall 1 k+C^2 := by
    rw [mu,f1,f2,f3,f4]; dsimp only [C]; ring
  have deg : ((n+2:ℕ):ℝ)=N := by simp [N]
  constructor
  · change B p (n+2) U=_; rw [funext mu]
    simp only [Badd,Bmul,moments,Bconst]; simp only [deg,f1,f2]
    dsimp only [A,D]; field_simp [pn.ne',qn.ne']; ring
  · change B p (n+2) _=_; simp only [pt,Badd,Bmul,moments,Bconst]; simp only [deg,f1,f2,f3,f4]
    dsimp only [A,D,C,v]; field_simp [pn.ne',qn.ne']; ring

end InformationTheory

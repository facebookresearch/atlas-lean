/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Serial retries and first-trial replicas under phase switching -/

@[expose] public section
namespace RetryPhase

/-- **Survivors retain both the mass and the current phase of the unfinished trial.**
The two initial phase masses are $w$ and $1-w$. A trial fails with probability
$p$ or $q$ according to its phase. After each failure the phase stays with
probability $s$ and otherwise switches. The register gives the two remaining
masses after $n$ consecutive failures. Probabilities lie in the unit interval;
the same recursion is defined for arbitrary real weights.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
trials. The switching rule is local. Defined here. -/
def live (p q s w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (w,1-w)
  | n+1 => let a:=live p q s w n
           (s*p*a.1+(1-s)*q*a.2,(1-s)*p*a.1+s*q*a.2)

/-- **Serial survival is the total mass still retrying after a given number of failures.**
The first phase has initial mass $w$, the failure rates are $p,q$, and after
a failure the chance of staying in its phase is $s$. Sum the remaining masses
in the two phases at the specified natural time. The time-zero reading is one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random trials. The
survival readout is local. Defined here. -/
def serial (p q s w : ℝ) (n : ℕ) : ℝ := (live p q s w n).1+(live p q s w n).2

/-- **A shared initial phase gives a separate all-failure reading for simultaneous copies.**
All $n$ first trials share one phase drawn with weights $w$ and $1-w$. Their
outcomes are independent within that phase, using the respective failure
rates $p$ and $q$. There is no serial phase transition between these copies.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent trials.
The shared-phase register is local. Defined here. -/
def copies (p q w : ℝ) (n : ℕ) : ℝ := w*p^n+(1-w)*q^n

private theorem zero (p q s w : ℝ) : serial p q s w 0=1 := by simp [serial,live]
private theorem first (p q s w : ℝ) : serial p q s w 1=copies p q w 1 := by
  simp [serial,live,copies]; ring

private theorem step (p q s w : ℝ) (n : ℕ) : serial p q s w (n+2)=
    s*(p+q)*serial p q s w (n+1)-(2*s-1)*p*q*serial p q s w n := by
  simp only [serial,live]; ring

private theorem same (p q s w P Q S W : ℝ) (m : copies p q w 1 = copies P Q W 1)
    (t : s * (p + q) = S * (P + Q)) (d : (2 * s - 1) * p * q = (2 * S - 1) * P * Q) :
    ∀ n,serial p q s w n=serial P Q S W n := by
  intro n; induction n using Nat.twoStepInduction with
  | zero => simp [zero]
  | one => simpa only [first] using m
  | more n a b => rw [step,step P Q S W,t,d,b,a]

private theorem recover (p q s w P Q S W : ℝ) (obs : ∀ i ≤ 3, serial p q s w i = serial P Q S W i)
    (distinct : serial p q s w 2 ≠ (serial p q s w 1) ^ 2) :
    s*(p+q)=S*(P+Q) ∧ (2*s-1)*p*q=(2*S-1)*P*Q := by
  let m:=serial p q s w 1; let v:=serial p q s w 2
  let t:=s*(p+q); let T:=S*(P+Q); let d:=(2*s-1)*p*q; let D:=(2*S-1)*P*Q
  have a : v=t*m-d := by simpa [v,t,m,d,zero] using step p q s w 0
  have b : v=T*m-D := by
    dsimp [v,T,m,D]; rw [obs 2 (by decide),obs 1 (by decide)]
    simpa [zero] using step P Q S W 0
  have c:=obs 3 (by decide)
  rw [step p q s w 1,step P Q S W 1,←obs 2 (by decide),←obs 1 (by decide)] at c
  change t*v-d*m=T*v-D*m at c
  have h : (t-T)*(v-m^2)=0 := by linear_combination c+m*(a-b)
  have tT:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr distinct))
  exact ⟨tT,by change d=D; rw [tT] at a; linarith⟩

private theorem second (p q w : ℝ) : copies p q w 2=copies p q w 1*(p+q)-p*q := by
  simp [copies]; ring

/-- **A short serial survey and a paired replica leave at most two candidate rate sums.**
Compare two models with a positive reference first failure mean $m$.
Write $u$ for the reference two-copy
reading. Assume the two-step serial reading differs from the square of the
one-step reading. If the serial readings through three failures and the
paired replica agree, the rival sum of its two failure rates is either the
reference sum or $2su/m$, where $s$ is the reference stay probability.
These alternatives apply before enforcing all probability bounds.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random trials. The
companion-sum ambiguity is local. Proved here. -/
theorem companion (p q s w P Q S W : ℝ)
    (mean : 0 < copies p q w 1) (distinct : serial p q s w 2 ≠ (serial p q s w 1) ^ 2)
    (obs : ∀ i ≤ 3, serial p q s w i = serial P Q S W i)
    (pair : copies p q w 2 = copies P Q W 2) :
    P+Q=p+q ∨ P+Q=2*s*copies p q w 2/copies p q w 1 := by
  have ⟨t,d⟩:=recover p q s w P Q S W obs distinct
  have m:=obs 1 (by decide); simp only [first] at m
  have e:=second p q w; have E:=second P Q W; rw [←pair,←m] at E
  let z:=p+q; let Z:=P+Q; let M:=copies p q w 1; let u:=copies p q w 2
  change s*z=S*Z at t; change u=M*z-p*q at e; change u=M*Z-P*Q at E
  have h : (Z-z)*(M*Z-2*s*u)=0 := by
    linear_combination Z*d-(2*s-1)*Z*e+(2*S-1)*Z*E-2*(M*Z-u)*t
  rcases mul_eq_zero.mp h with a|b
  · exact Or.inl (sub_eq_zero.mp a)
  · right; apply (eq_div_iff mean.ne').mpr; linarith

/-- **The mean, replica pair and candidate sum give an exact test for a fitted serial law.**
Let $m,u$ be the first and second first-trial replica readings of the
reference, and let $s$ be its stay probability and $p,q$ its failure rates.
The reference two-failure serial reading differs from the square
of its first reading. For any proposed real parameters the serial readings
at every length and the paired replica agree exactly when the rival mean is
$m$, its rate product is $m$ times its rate sum minus $u$, and the two
expressions $s(p+q)$ and $(2s-1)pq$ agree between the models. For physical fits
the candidate rates, stay probability and phase weight must additionally be
probabilities. No extrapolation assumption is made about later lengths.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite trials. The
all-length fit criterion is local. Proved here. -/
theorem fits (p q s w P Q S W : ℝ) (distinct : serial p q s w 2 ≠ (serial p q s w 1) ^ 2) :
    ((∀ n,serial p q s w n=serial P Q S W n) ∧ copies p q w 2=copies P Q W 2) ↔
      copies p q w 1=copies P Q W 1 ∧ P*Q=copies p q w 1*(P+Q)-copies p q w 2 ∧
      s*(p+q)=S*(P+Q) ∧ (2*s-1)*p*q=(2*S-1)*P*Q := by
  constructor
  · rintro ⟨o,b⟩; have m:=o 1; simp only [first] at m
    have z:=second P Q W; rw [←m,←b] at z
    exact ⟨m,by linarith,recover _ _ _ _ _ _ _ _ (fun i _ => o i) distinct⟩
  · rintro ⟨m,b,t,d⟩; refine ⟨same _ _ _ _ _ _ _ _ m t d,?_⟩; rw [second P Q W,←m,b]; ring

private theorem third (p q w : ℝ) : copies p q w 3=copies p q w 2*(p+q)-copies p q w 1*(p*q) := by
  simp [copies]; ring

/-- **A three-copy first trial resolves the two-rate ambiguity.**
Order both pairs of distinct failure rates increasingly. Give the reference
a positive rate sum and both initial phases positive mass. If all three
first-trial replica readings agree and the stay-weighted sums of the two
rates agree, both sorted rate pairs, both initial mixtures and both stay
probabilities coincide. The stay-weighted sums are available from the short
serial survey when its two-step reading is not the squared one-step reading.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies repeated trials. The
three-copy separation is local. Proved here. -/
theorem resolve (p q s w P Q S W : ℝ) (pq : p < q) (PQ : P < Q) (pos : 0 < p + q)
    (wp : 0 < w) (wl : w < 1) (one : copies p q w 1 = copies P Q W 1)
    (two : copies p q w 2 = copies P Q W 2) (three : copies p q w 3 = copies P Q W 3)
    (trace : s * (p + q) = S * (P + Q)) : p=P ∧ q=Q ∧ s=S ∧ w=W := by
  let m:=copies p q w 1; let u:=copies p q w 2
  have variance : 0<u-m^2 := by
    have eq : u-m^2=w*(1-w)*(p-q)^2 := by simp [u,m,copies]; ring
    rw [eq]; exact mul_pos (mul_pos wp (sub_pos.mpr wl)) (sq_pos_of_ne_zero (sub_ne_zero.mpr pq.ne))
  have e:=second p q w; have E:=second P Q W; rw [←one,←two] at E
  rw [third,third P Q W,←one,←two] at three
  change u=m*(p+q)-p*q at e; change u=m*(P+Q)-P*Q at E
  change u*(p+q)-m*(p*q)=u*(P+Q)-m*(P*Q) at three
  have h : (u-m^2)*((p+q)-(P+Q))=0 := by linear_combination three+m*(e-E)
  have z:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left variance.ne')
  have prod : p*q=P*Q := by linarith only [e,E,show m*(p+q)=m*(P+Q) by rw [z]]
  have roots : (p-P)*(p-Q)=0 := by linear_combination p*z-prod
  rcases mul_eq_zero.mp roots with eq|bad
  · have eq':=sub_eq_zero.mp eq
    subst P
    have e' : q=Q := by linarith
    subst Q
    have ss:=mul_right_cancel₀ pos.ne' trace
    simp only [copies,pow_one] at one
    have h : (w-W)*(p-q)=0 := by linear_combination one
    exact ⟨rfl,rfl,ss,sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr pq.ne))⟩
  · linarith

/-- **Two strictly interior switching models agree at every serial time and on the paired replica.**
One model has failure rates one quarter and two thirds, stay probability
thirteen fourteenths and first-phase weight two fifths. The rival uses one
third and three quarters, eleven fourteenths and three fifths. Their serial
laws and paired readings coincide with a nonzero serial Hankel determinant;
the three-copy readings differ.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random trials. The
distinct physical fits are exhibited here. Proved here. -/
theorem twin :
    (∀ n,serial (1/4) (2/3) (13/14) (2/5) n=serial (1/3) (3/4) (11/14) (3/5) n) ∧
      copies (1/4) (2/3) (2/5) 2=copies (1/3) (3/4) (3/5) 2 ∧
      serial (1/4) (2/3) (13/14) (2/5) 2≠(serial (1/4) (2/3) (13/14) (2/5) 1)^2 ∧
      copies (1/4) (2/3) (2/5) 3≠copies (1/3) (3/4) (3/5) 3 := by
  constructor
  · apply same <;> norm_num [copies]
  · norm_num [copies,serial,live]

end RetryPhase

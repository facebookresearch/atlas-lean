/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem twoRoots (s z : ℝ) (ps : 0 < s) (pz : 0 < z) (room : 4 * z ≤ s ^ 2) :
    ∃ x y : ℝ, 0 < x ∧ x ≤ y ∧ x+y=s ∧ x*y=z := by
  let d := Real.sqrt (s^2-4*z)
  have dd : d^2=s^2-4*z := Real.sq_sqrt (sub_nonneg.mpr room)
  have pd : 0≤d := Real.sqrt_nonneg _
  have less : d<s := by
    by_contra! g; have w := mul_nonneg (sub_nonneg.mpr g) (add_nonneg pd ps.le)
    nlinarith only [w,dd,pz]
  exact ⟨(s-d)/2,(s+d)/2,by linarith only [less],by linarith only [pd],by ring,
    by linear_combination -dd/4⟩

/-- **Three alternating alarm runs leave a sharp interval of hidden adjacent-pair frequencies.**
An iid stream has two distinguished names with positive masses $p,q$ and $p+q\le1$.
An adjacent pair in forward or reverse order independently rings with probabilities
$a,b$ in $(0,1]$; no other pair rings. The monitor does not report direction. Read the
probabilities of one, two and three consecutive rings. Put $A=pq(a+b)$, $E=pqab$ and
$S=p+q$: the three readings are $A,ES,EA$, so all three parameters are observable.
Every longer all-ringing run is then fixed. Across all models with the same readings,
the product of the two name masses fills exactly the closed interval from $A-E$ to
$\min(S^2/4,A^2/(4E))$. This includes endpoints with a certain alarm or equal roots.
If the forward one-edge frequency $F$ is also recorded, the product is $F(A-F)/E$,
which fixes both directional alarm chances and the name masses up to interchange.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The alternating-alarm interval and directional audit are derived here. -/
theorem adjacent_alarm_product_interval (p q a b : ℝ) (pos : 0 < p ∧ 0 < q ∧ p + q ≤ 1)
    (pa : a ∈ Ioc (0 : ℝ) 1) (pb : b ∈ Ioc (0 : ℝ) 1) :
    let A := p*q*(a+b); let E := p*q*a*b; let S := p+q
    let runs := fun (p q a b : ℝ) => Nat.rec (motive := fun _ => ℝ × ℝ) (p*q*a,p*q*b)
      (fun _ v => (v.2*q*a,v.1*p*b))
    let read := fun p q a b n => (runs p q a b n).1+(runs p q a b n).2
    let ok := fun P Q c d : ℝ => 0<P ∧ 0<Q ∧ P+Q≤1 ∧ c∈Ioc (0 : ℝ) 1 ∧ d∈Ioc (0 : ℝ) 1
    let match3 := fun P Q c d : ℝ => ∀ n : Fin 3,read P Q c d n.val=read p q a b n.val
    (∀ P Q c d,ok P Q c d → (match3 P Q c d ↔
      P*Q*(c+d)=A ∧ P*Q*c*d=E ∧ P+Q=S)) ∧
      (∀ P Q c d,ok P Q c d → match3 P Q c d → ∀ n,read P Q c d n=read p q a b n) ∧
      (∀ z : ℝ,(∃ P Q c d,ok P Q c d ∧ match3 P Q c d ∧ P*Q=z) ↔
        z∈Icc (A-E) (min (S^2/4) (A^2/(4*E)))) ∧
      (∀ P Q c d,ok P Q c d → match3 P Q c d → let F := P*Q*c
        P*Q=F*(A-F)/E ∧ c=F/(P*Q) ∧ d=(A-F)/(P*Q) ∧ (P-p)*(P-q)=p*q-P*Q) := by
  intro A E S runs read ok match3
  have epos : 0<E := by dsimp only [E]; positivity [pos.1,pos.2.1,pa.1,pb.1]
  have apos : 0<A := by dsimp only [A]; positivity [pos.1,pos.2.1,pa.1,pb.1]
  have spos : 0<S := add_pos pos.1 pos.2.1
  have r0 P Q c d : read P Q c d 0=P*Q*(c+d) := by dsimp [read,runs]; ring
  have r1 P Q c d : read P Q c d 1=(P*Q*c*d)*(P+Q) := by dsimp [read,runs]; ring
  have step P Q c d n : read P Q c d (n+2)=(P*Q*c*d)*read P Q c d n := by
    dsimp only [read,runs]; ring
  have e0 : read p q a b 0=A := r0 ..; have e1 : read p q a b 1=E*S := r1 ..
  have triple P Q c d : match3 P Q c d ↔ P*Q*(c+d)=A ∧ P*Q*c*d=E ∧ P+Q=S := by
    constructor
    · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2
      change read P Q c d 0=read p q a b 0 at h0; rw [e0] at h0
      change read P Q c d 1=read p q a b 1 at h1; rw [r1,e1] at h1
      change read P Q c d (0+2)=read p q a b (0+2) at h2; rw [step,step,h0,e0] at h2
      have eq := mul_right_cancel₀ apos.ne' h2; rw [eq] at h1
      exact ⟨(r0 ..).symm.trans h0,eq,mul_left_cancel₀ epos.ne' h1⟩
    · rintro ⟨l,m,r⟩ n; fin_cases n
      · exact (r0 ..).trans (l.trans e0.symm)
      · change read P Q c d 1=read p q a b 1; rw [r1,m,r,e1]
      · change read P Q c d (0+2)=read p q a b (0+2); rw [step,step,m,r0,l,e0]
  refine ⟨fun P Q c d _ => triple P Q c d,?_,?_,?_⟩
  · intro P Q c d _ h n; obtain ⟨l,m,r⟩ := (triple ..).mp h
    induction n using Nat.twoStepInduction with
    | zero => exact h 0
    | one => exact h 1
    | more n ih _ => rw [step,step,m,ih]
  · intro z; constructor
    · rintro ⟨P,Q,c,d,h,m,rfl⟩; obtain ⟨l,m,r⟩ := (triple ..).mp m
      have pz := mul_pos h.1 h.2.1; have cc := h.2.2.2.1; have dd := h.2.2.2.2
      rw [←l,←m,←r]; refine ⟨?_,le_min ?_ ?_⟩
      · nlinarith only [mul_nonneg pz.le (mul_nonneg (sub_nonneg.mpr cc.2) (sub_nonneg.mpr dd.2))]
      · nlinarith only [sq_nonneg (P-Q)]
      · apply (le_div_iff₀ (by positivity [cc.1,dd.1] : 0<4*(P*Q*c*d))).mpr
        nlinarith only [sq_nonneg (P*Q*(c-d))]
    · rintro ⟨lo,hi⟩; obtain ⟨hs,ha⟩ := le_min_iff.mp hi
      have ae : E<A := by
        dsimp only [A,E]; have z := mul_nonneg pa.1.le (sub_nonneg.mpr pb.2)
        have e := mul_pos (mul_pos pos.1 pos.2.1) (show 0<a+b-a*b by linarith only [z,pb.1])
        nlinarith only [e]
      have pz : 0<z := (sub_pos.mpr ae).trans_le lo
      obtain ⟨P,Q,pP,pq,s,p⟩ := twoRoots S z spos pz (by linarith only [hs])
      have t := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) epos)).mp ha
      have bound : 4*(E/z)≤(A/z)^2 := by field_simp [pz.ne']; nlinarith only [t]
      obtain ⟨c,d,pc,cd,cs,cp⟩ := twoRoots (A/z) (E/z) (div_pos apos pz) (div_pos epos pz) bound
      have both : A≤2*z := by
        have u := mul_nonneg pa.1.le (sub_nonneg.mpr pb.2)
        have v := mul_nonneg pb.1.le (sub_nonneg.mpr pa.2)
        have e : 2*E≤A := by
          dsimp only [A,E]; nlinarith only [mul_nonneg (mul_pos pos.1 pos.2.1).le (add_nonneg u v)]
        linarith only [lo,e]
      have posf : (1-c)*(1-d)≥0 := by
        have u := (eq_div_iff pz.ne').mp cs; have v := (eq_div_iff pz.ne').mp cp
        apply (nonneg_of_mul_nonneg_left (b:=z) _ pz)
        nlinarith only [lo,u,v]
      have du : d≤1 := by
        by_contra! bad; have sum := cs.trans_le ((div_le_iff₀ pz).mpr both)
        have cu : c<1 := by linarith only [bad,sum]
        exact (mul_neg_of_pos_of_neg (sub_pos.mpr cu) (sub_neg.mpr bad)).not_ge posf
      refine ⟨P,Q,c,d,⟨pP,pP.trans_le pq,s.trans_le pos.2.2,⟨pc,cd.trans du⟩,pc.trans_le cd,du⟩,
        (triple ..).mpr ⟨?_,?_,s⟩,p⟩
      · rw [p,cs,mul_div_cancel₀ _ pz.ne']
      · rw [mul_assoc,p,cp,mul_div_cancel₀ _ pz.ne']
  · intro P Q c d h m F; obtain ⟨l,m,r⟩ := (triple ..).mp m
    have pq := (mul_pos h.1 h.2.1).ne'; dsimp only [F]; rw [←l,←m]
    refine ⟨(eq_div_iff (mul_pos (mul_pos (mul_pos h.1 h.2.1) h.2.2.2.1.1) h.2.2.2.2.1).ne').mpr ?_,
      (eq_div_iff pq).mpr ?_,(eq_div_iff pq).mpr ?_,?_⟩
    · ring
    · ring
    · ring
    · dsimp only [S] at r; linear_combination P*r

end MathlibExt.Probability

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A flat Brier learning curve can conceal a sharp positive holdout penalty.**
For $0<p<1$, $k>0$, $m\in[0,1]$ and $h\in[0,1]$ put $V=p(1-p)$ and define the score
$L(t)=V+(tV+k^2(m-p)^2)/(t+k)^2-2hV/(t+k)$. The values $L(1)$, $L(2)$, $L(3)$ agree exactly when
$h=1/2$ and $k(m-p)^2=V$, and then $L(j)=V$ for every positive integer $j$. At a positive integer
$n$, let $r=(\sqrt{n^2+8n}-n)/4$. Under that flatness condition, the difference between $L(n)$
at $h=0$ and at the given $h$ is at most $r/((1+r)^2(n+r))$; this value is attained with $m=0$ or
$m=1$, and equality forces the smaller of $p/(1-p)$ and $(1-p)/p$ to equal $r$.

Read as an experiment: if a Bernoulli mean $p$ is estimated from the success count in $t$
independent draws by adding prior mass $k$ at $m$, and the estimate is scored against a fresh
outcome except that with probability $h$ the scored outcome is a uniformly chosen training draw,
then $L(t)$ is the expected Brier score; that identification is not proved here, and the theorem
concerns the formula $L$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.54, p. 187, contrasts training and fresh-sample loss.
Proved here: the physical flat-score condition and the sharp holdout loss it conceals.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem flat_brier_holdout_penalty (n : ℕ) (sample : 0 < n) :
    let V:=fun p : ℝ => p*(1-p)
    let L:=fun p k m h t : ℝ => V p+(t*V p+k^2*(m-p)^2)/(t+k)^2-2*h*V p/(t+k)
    let flat:=fun p k m h => L p k m h 1=L p k m h 2 ∧ L p k m h 2=L p k m h 3
    let r:=(Real.sqrt ((n:ℝ)^2+8*n)-n)/4
    let B:=r/((1+r)^2*(n+r))
    (∀ p∈Ioo (0:ℝ) 1,∀ k>0,∀ m∈Icc (0:ℝ) 1,∀ h∈Icc (0:ℝ) 1,
      (flat p k m h ↔ h=1/2 ∧ k*(m-p)^2=V p) ∧
      (flat p k m h → ∀ j : ℕ,0<j → L p k m h j=V p)) ∧
      IsGreatest {e | ∃ p∈Ioo (0:ℝ) 1,∃ k>0,∃ m∈({0,1}:Set ℝ),flat p k m (1/2) ∧
        e=L p k m 0 n-L p k m (1/2) n} B ∧
      ∀ p∈Ioo (0:ℝ) 1,∀ k>0,∀ m∈Icc (0:ℝ) 1,∀ h∈Icc (0:ℝ) 1,flat p k m h →
        L p k m 0 n-L p k m h n≤B ∧ (L p k m 0 n-L p k m h n=B →
          min (p/(1-p)) ((1-p)/p)=r) := by
  intro V L flat r B; have np : 0<(n:ℝ) := by exact_mod_cast sample
  have phys p (pi : p∈Ioo (0:ℝ) 1) k (kp : 0<k) m h :
      flat p k m h ↔ h=1/2 ∧ k*(m-p)^2=V p := by
    let A:=(1-2*h)*V p; let C:=k^2*(m-p)^2-k*V p
    have form t (tp : 0<t) : L p k m h t=V p+A/(t+k)+C/(t+k)^2 := by
      dsimp only [L,A,C]; field_simp; ring
    constructor
    · rintro ⟨e,f⟩; rw [form 1 (by norm_num),form 2 (by norm_num)] at e
      rw [form 2 (by norm_num),form 3 (by norm_num)] at f
      field_simp at e f
      have az : A=0 := by
        apply mul_right_cancel₀ (by positivity : 0<2*(k+2)^2).ne'
        linear_combination (3+2*k)*f-(5+2*k)*e
      have cz : C=0 := by
        rw [az] at e; have aux : C*(3+2*k)=0 := by linear_combination e
        exact (mul_eq_zero.mp aux).resolve_right (by positivity)
      have vv:=mul_pos pi.1 (sub_pos.mpr pi.2); change 0<V p at vv
      have hz:=(mul_eq_zero.mp az).resolve_right vv.ne'
      refine ⟨by linarith,?_⟩
      apply mul_left_cancel₀ kp.ne'; dsimp only [C] at cz; linear_combination cz
    · rintro ⟨rfl,e⟩; have z : C=0 := by dsimp only [C]; linear_combination k*e
      dsimp only [flat]; rw [form 1 (by norm_num),form 2 (by norm_num),form 3 (by norm_num),z]
      dsimp [A]; ring_nf; trivial
  have rp : 0<r := by
    dsimp only [r]; have sq:=Real.sq_sqrt (show 0≤(n:ℝ)^2+8*n by positivity)
    by_contra! bad; nlinarith only [sq,np,
      mul_self_le_mul_self (Real.sqrt_nonneg _) (by linarith : Real.sqrt ((n:ℝ)^2+8*n)≤n)]
  have root : 2*r^2+(n:ℝ)*r=n := by
    dsimp only [r]; nlinarith only [Real.sq_sqrt (show 0≤(n:ℝ)^2+8*n by positivity)]
  have ru : r<1 := by
    by_contra! bad; nlinarith only [root,mul_le_mul_of_nonneg_left bad np.le,sq_pos_of_pos rp]
  let F:=fun t : ℝ=>t/((1+t)^2*(n+t))
  have opt t (tp : 0<t) : F t≤B ∧ (F t=B → t=r) := by
    have identity : r*((1+t)^2*(n+t))-t*((1+r)^2*(n+r))=(t-r)^2*(r*t+n/r) := by
      field_simp; linear_combination t*(t-r)*(r+1)*root
    have pos : 0<r*t+n/r := by positivity
    dsimp only [F,B]
    rw [div_le_div_iff₀ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    refine ⟨by nlinarith only [identity,mul_nonneg (sq_nonneg (t-r)) pos.le],?_⟩
    intro e
    by_contra ne; nlinarith only [identity,e,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pos]
  have bound p (pi : p∈Ioo (0:ℝ) 1) k (kp : 0<k) m (mi : m∈Icc (0:ℝ) 1) h (fl : flat p k m h) :
      L p k m 0 n-L p k m h n≤B ∧ (L p k m 0 n-L p k m h n=B → min (p/(1-p)) ((1-p)/p)=r) := by
    obtain ⟨rfl,e⟩:=(phys _ pi _ kp _ _).mp fl
    have pen : L p k m 0 n-L p k m (1/2) n=V p/(n+k) := by dsimp only [L]; ring
    let a:=min p (1-p); let b:=max p (1-p); have ap : 0<a := lt_min pi.1 (sub_pos.mpr pi.2)
    have bp : 0<b := pi.1.trans_le (le_max_left ..)
    have sum : a+b=1 := by dsimp only [a,b]; rw [min_add_max]; ring
    have prod : V p=a*b := by rcases le_total p (1-p) with l|l <;> simp [a,b,V, *]; ring
    have sq : (m-p)^2≤b^2 := by
      apply sq_le_sq'; · change -max p (1-p)≤m-p; linarith only [le_max_left p (1-p),mi.1]
      · change m-p≤max p (1-p); linarith only [le_max_right p (1-p),mi.2]
    let t:=a/b; have tp : 0<t := div_pos ap bp
    have km : t≤k := by
      apply (div_le_iff₀ bp).mpr; rw [prod] at e
      apply le_of_mul_le_mul_right _ bp; nlinarith only [e,mul_le_mul_of_nonneg_left sq kp.le]
    have odds : min (p/(1-p)) ((1-p)/p)=t := by
      rcases le_total p (1-p) with l|l
      · simp only [t,a,b,min_eq_left l,max_eq_right l]; apply min_eq_left
        rw [div_le_div_iff₀ (sub_pos.mpr pi.2) pi.1]
        nlinarith only [mul_self_le_mul_self pi.1.le l]
      · simp only [t,a,b,min_eq_right l,max_eq_left l]; apply min_eq_right
        rw [div_le_div_iff₀ pi.1 (sub_pos.mpr pi.2)]
        nlinarith only [mul_self_le_mul_self (sub_pos.mpr pi.2).le l]
    have tb : (1+t)*b=1 := by dsimp only [t]; field_simp; linarith only [sum]
    have id : F t=V p/(n+t) := by
      dsimp only [F]; rw [prod,←div_div]; congr 1
      apply (div_eq_iff (by positivity : 0<(1+t)^2).ne').mpr
      have ta : t*b=a := div_mul_cancel₀ _ bp.ne'
      calc t = a*(1+t) := by linear_combination (1+t)*ta-t*tb
           _ = a*b*(1+t)^2 := by linear_combination -a*(1+t)*tb
    have cap : V p/(n+k)≤F t := by
      rw [id,prod]
      exact div_le_div_of_nonneg_left (mul_nonneg ap.le bp.le) (by positivity) (by linarith)
    rw [pen,odds]
    exact ⟨cap.trans (opt _ tp).1,fun eq=>(opt _ tp).2 (le_antisymm (opt _ tp).1 (eq ▸ cap))⟩
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro p pi k kp m _ h _; refine ⟨phys _ pi _ kp _ _,?_⟩; intro fl j pos
    obtain ⟨rfl,e⟩:=(phys _ pi _ kp _ _).mp fl; dsimp only [L]; field_simp; linear_combination k*e
  · let p:=r/(1+r); have pp : 0<p := div_pos rp (by positivity)
    have pu : p<1 := (div_lt_one (by positivity)).mpr (by linarith)
    have comp : 1-p=1/(1+r) := by dsimp only [p]; field_simp; ring
    have e : r*(1-p)^2=V p := by dsimp only [V]; rw [comp]; dsimp only [p]; ring
    refine ⟨p,⟨pp,pu⟩,r,rp,1,by simp,(phys _ ⟨pp,pu⟩ _ rp _ _).mpr ⟨rfl,e⟩,?_⟩
    dsimp only [L,V,B]; rw [comp]; dsimp only [p]; field_simp; ring
  · rintro z ⟨p,pi,k,kp,m,mi,fl,rfl⟩; rcases mi with (rfl|z)
    · exact (bound _ pi _ kp 0 (by constructor <;> norm_num) _ fl).1
    · have mm : m=1 := z; subst m; exact (bound _ pi _ kp 1 (by constructor <;> norm_num) _ fl).1
  · intro p pi k kp m mi h _; exact bound _ pi _ kp _ mi _

end InformationTheory

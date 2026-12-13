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

/-- **Unknown correlation between two periodic updates shifts the safest phase.**
In each unit cycle try two updates, one at the start and one at phase $t$ in the closed unit
interval. A delivery resets age to zero; otherwise age grows at speed one. Cycles are
independent. Within a cycle the success marginals are $p\ge1/2$ and $q>0$, with $p+q\le1$; the
probability $c$ of two successes is unknown throughout $[0,q]$. Minimize the worst excess in
stationary cycle-average age over an oracle knowing $c$. The oracle uses $c/(2pq)$. The unique
robust phase is $h=\sqrt{p+q}/(2p(\sqrt p+\sqrt{p+q}))$, strictly past halfway between the two
extreme oracle phases. At this design the excess is largest only at the two endpoint couplings,
with value $pq h^2/(p+q)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.37, p. 471, considers a channel with missing reports.
Proved here: the sharp periodic age regret under undetermined within-cycle delivery dependence.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem correlated_update_phase_regret (p q : ℝ) (pbig : 1 / 2 ≤ p) (qp : 0 < q)
    (total : p + q ≤ 1) :
    let z:=fun c t : ℝ => (1-q*t)/(p+q-c)
    let age:=fun c t : ℝ => t*(1-p)*z c t+t^2/2+(1-t)*(z c t-1+t)+(1-t)^2/2
    let o:=fun c : ℝ => c/(2*p*q); let R:=fun c t => age c t-age c (o c)
    let h:=Real.sqrt (p+q)/(2*p*(Real.sqrt p+Real.sqrt (p+q))); let V:=p*q*h^2/(p+q)
    (∀ c∈Icc 0 q,0≤1-p-q+c ∧ o c∈Icc (0:ℝ) 1 ∧ ∀ t∈Icc (0:ℝ) 1,0≤R c t ∧ (R c t=0 ↔ t=o c)) ∧
      h∈Ioc (o q/2) 1 ∧ (∀ c∈Icc 0 q,R c h≤V ∧ (R c h=V ↔ c=0 ∨ c=q)) ∧
      ∀ t∈Icc (0:ℝ) 1,(∀ c∈Icc 0 q,R c t≤V) ↔ t=h := by
  intro z age o R h V; have pp : 0<p := by linarith
  let a:=Real.sqrt p; let b:=Real.sqrt (p+q); have ap : 0<a := Real.sqrt_pos.mpr pp
  have bp : 0<b := Real.sqrt_pos.mpr (add_pos pp qp)
  have aa : a^2=p := Real.sq_sqrt pp.le; have bb : b^2=p+q := Real.sq_sqrt (add_pos pp qp).le
  have den c (hc : c∈Icc 0 q) : 0<p+q-c := by linarith only [hc.2,pp]
  have cost c (hc : c∈Icc 0 q) t : R c t=p*q*(t-o c)^2/(p+q-c) := by
    dsimp only [R,age,z,o]; field_simp [(den _ hc).ne']; ring
  have oh : o q=1/(2*p) := by dsimp only [o]; field_simp
  have hh : 2*p*(a+b)*h=b := by change _*(b/(2*p*(a+b)))=_; field_simp
  have hp : 0<h := div_pos bp (mul_pos (by linarith) (add_pos ap bp))
  have hbal : (o q-h)*b=h*a := by
    apply mul_left_cancel₀ (show 2*p≠0 by positivity); rw [oh]; field_simp; linear_combination -hh
  have before : h<o q := by
    exact sub_pos.mp (pos_of_mul_pos_left (hbal.trans_gt (mul_pos hp ap)) bp.le)
  have zero : (0:ℝ)∈Icc 0 q := ⟨le_rfl,qp.le⟩; have end' : q∈Icc 0 q := ⟨qp.le,le_rfl⟩
  have gap c (hc : c∈Icc 0 q) : (R c h-V)*(4*p*q*(p+q-c))=c*(c-q) := by
    have at0 : R 0 h=V := by rw [cost _ zero]; simp [V,o]
    have atq : R q h=V := by
      rw [cost _ end']; dsimp only [V]; rw [add_sub_cancel_right]; field_simp
      have sq:=congrArg (·^2) hbal
      nlinarith only [sq,congrArg (fun x=>(o q-h)^2*x) bb,congrArg (fun x=>h^2*x) aa]
    have poly x (hx : x∈Icc 0 q) : (R x h-V)*(4*p*q*(p+q-x))=
        x^2+(4*p*q*(V-h))*x+(4*p*q)*(p*q*h^2-(p+q)*V) := by
      rw [cost _ hx]; dsimp only [o]; field_simp [(den _ hx).ne']; ring
    have u:=poly _ zero; have v:=poly _ end'; rw [at0] at u; rw [atq] at v
    rw [poly _ hc]; apply mul_left_cancel₀ qp.ne'; linear_combination (c-q)*u-c*v
  constructor
  · intro c hc; have feas : o c∈Icc (0:ℝ) 1 := by
      dsimp only [o]; constructor
      · exact div_nonneg hc.1 (by positivity)
      · apply (div_le_one (by positivity)).mpr
        nlinarith only [hc.2,mul_le_mul_of_nonneg_right pbig qp.le]
    refine ⟨by linarith only [total,hc.1],feas,?_⟩; intro t _; rw [cost _ hc]; constructor
    · exact div_nonneg (mul_nonneg (mul_pos pp qp).le (sq_nonneg _)) (den _ hc).le
    · rw [div_eq_zero_iff,mul_eq_zero]; simp [(den _ hc).ne',(mul_pos pp qp).ne',sub_eq_zero]
  · have bound c (hc : c∈Icc 0 q) : R c h≤V ∧ (R c h=V ↔ c=0 ∨ c=q) := by
      have e:=gap c hc; have pos:=mul_pos (show 0<4*p*q by positivity) (den _ hc)
      have cap:=mul_nonpos_of_nonneg_of_nonpos hc.1 (sub_nonpos.mpr hc.2)
      refine ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_left (e.trans_le cap) pos),?_⟩
      constructor
      · intro ok
        rw [ok,sub_self,zero_mul] at e; exact (mul_eq_zero.mp e.symm).imp id sub_eq_zero.mp
      · intro hit; have zc : c*(c-q)=0 := by rcases hit with rfl|rfl <;> ring
        rw [zc] at e; exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right pos.ne')
    have greater : a<b := by apply Real.sqrt_lt_sqrt pp.le; linarith
    refine ⟨⟨?_,before.le.trans ?_⟩,bound,?_⟩
    · apply lt_of_mul_lt_mul_right _ bp.le; nlinarith only [hbal,mul_pos hp (sub_pos.mpr greater)]
    · rw [oh]; apply (div_le_one (by positivity)).mpr; linarith
    · intro t ht; constructor
      · intro win; rcases lt_trichotomy t h with low|eq|high
        · exfalso; have e:=(bound _ end').2.mpr (Or.inr rfl); have k:=(win _ end').trans_eq e.symm
          rw [cost _ end',cost _ end',div_le_div_iff_of_pos_right (den _ end')] at k
          have l:=le_of_mul_le_mul_left k (mul_pos pp qp)
          nlinarith only [l,mul_pos (sub_pos.mpr low)
            (show 0<2*o q-h-t by linarith only [before,low])]
        · exact eq
        · exfalso; have e:=(bound _ zero).2.mpr (Or.inl rfl); have k:=(win _ zero).trans_eq e.symm
          rw [cost _ zero,cost _ zero,div_le_div_iff_of_pos_right (den _ zero)] at k
          have l:=le_of_mul_le_mul_left k (mul_pos pp qp); simp only [o,zero_div,sub_zero] at l
          nlinarith only [l,mul_pos (sub_pos.mpr high) (add_pos hp (hp.trans high))]
      · rintro rfl c hc; exact (bound c hc).1

end InformationTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set Filter Topology

/-- **The best delayed read for two blind pairings of decaying modes is unique up to one tie.**
Two positive modes have unpaired amplitude pairs at consecutive times. In common units the
first pair is $1,1/v$ and the next is $hu,h$, where $0<h,u,v<1$. Either matching defines
two geometric decays. Read their mean another $k+1$ ticks after the second calibration, with
$k\ge0$. The two candidate mean readings separate most at the first $k$ where
$h(1-u^{k+3})(1-v^{k+2})\le(1-u^{k+2})(1-v^{k+1})$. If equality holds the next tick ties;
there are no other maximizing lags. The two original unpaired calibrations alone do not
favor one assignment. The design concerns the size of the separating read, not just whether
a third sample is theoretically enough to distinguish the assignments.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses identification of a dynamical model.
Proved here: all strongest subsequent mean readouts for the unpaired two-mode calibration.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_mode_pairing_lag_peak (h u v : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    let gap := fun k : ℕ => let n := k+2
      |(h^n+(h*u*v)^n/v)/2-((h*u)^n+(h*v)^n/v)/2|
    let P := fun k : ℕ => h*(1-u^(k+3))*(1-v^(k+2))
    let Q := fun k : ℕ => (1-u^(k+2))*(1-v^(k+1))
    ∃ m : ℕ,P m≤Q m ∧ (∀ j<m,Q j<P j) ∧ ∀ k : ℕ,
      gap k≤gap m ∧ (gap k=gap m ↔ k=m ∨ (P m=Q m ∧ k=m+1)) := by
  intro gap P Q
  have cut (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) (i : ℕ) : 0<1-x^(i+1) :=
    sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by omega))
  have qp k : 0<Q k := mul_pos (cut u hu (k+1)) (cut v hv k)
  have model k : gap k=h^(k+2)*Q k/2 := by
    dsimp only [gap,Q]; have raw :
        (h^(k+2)+(h*u*v)^(k+2)/v)/2-((h*u)^(k+2)+(h*v)^(k+2)/v)/2=
          h^(k+2)*((1-u^(k+2))*(1-v^(k+1)))/2 := by
      simp only [mul_pow]; rw [pow_succ v (k+1)]; field_simp [hv.1.ne']; ring
    rw [raw,abs_of_pos (div_pos (mul_pos (pow_pos hh.1 _) (qp k)) (by norm_num))]
  let T := fun k => P k/Q k
  have step k : gap (k+1)=gap k*T k := by
    have e : T k*Q k=P k := div_mul_cancel₀ _ (qp k).ne'
    have f : P k=h*Q (k+1) := by dsimp only [P,Q]; ring
    rw [model,model,pow_succ h (k+2)]; linear_combination h^(k+2)/2*(f-e)
  have gp k : 0<gap k := model k ▸ div_pos (mul_pos (pow_pos hh.1 _) (qp k)) (by norm_num)
  let D := fun x : ℝ => fun n : ℕ => (1-x^(n+2))/(1-x^(n+1))
  have tform k : T k=h*D u (k+1)*D v k := by
    dsimp only [T,P,Q,D]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have decr x (hx : x∈Ioo (0:ℝ) 1) n : D x (n+1)<D x n := by
    apply (div_lt_div_iff₀ (cut x hx (n+1)) (cut x hx n)).mpr
    have z := mul_pos (pow_pos hx.1 (n+1)) (sq_pos_of_ne_zero (sub_pos.mpr hx.2).ne')
    simp only [pow_succ x (n+1+1),pow_succ x (n+1)] at *
    nlinarith only [z]
  have anti : StrictAnti T := strictAnti_nat_of_succ_lt (by
    intro k; rw [tform,tform]; apply mul_lt_mul''
    · exact mul_lt_mul_of_pos_left (decr u hu (k+1)) hh.1
    · exact decr v hv k
    · exact (mul_pos hh.1 (div_pos (cut u hu _) (cut u hu _))).le
    · exact (div_pos (cut v hv _) (cut v hv _)).le)
  have lim x (hx : x∈Ioo (0:ℝ) 1) (n : ℕ) : Tendsto (fun k : ℕ => 1-x^(k+n)) atTop (𝓝 1) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2
    simpa only [pow_add,zero_mul,sub_zero] using (tendsto_const_nhds (x:=1)).sub (t.mul_const (x^n))
  have conv : Tendsto T atTop (𝓝 h) := by
    have e := ((tendsto_const_nhds (x:=h)).mul (lim u hu 3)).mul (lim v hv 2)
    have k := e.div ((lim u hu 2).mul (lim v hv 1)) (by norm_num)
    change Tendsto T atTop (𝓝 ((h*1*1)/(1*1))) at k; simpa using k
  have ex : ∃ k,T k≤1 := (conv.eventually_lt_const hh.2).exists.imp fun _ lt => lt.le
  let m := Nat.find ex; have atM : T m≤1 := Nat.find_spec ex
  have pre j (jm : j<m) : 1<T j := lt_of_not_ge fun h => (not_lt_of_ge (Nat.find_min' ex h)) jm
  have left j (jm : j<m) : gap j<gap m := by
    apply strictMonoOn_of_lt_succ (s:=Iic m) (ordConnected_Iic) (f:=gap) ?_
      (show j∈Iic m from jm.le) (show m∈Iic m from self_mem_Iic) jm
    intro k _ hk hk'; change gap k<gap (k+1); rw [step]
    simpa using mul_lt_mul_of_pos_left (pre k (by exact hk')) (gp k)
  have right j (mj : m+1<j) : gap j<gap (m+1) := by
    apply strictAntiOn_of_succ_lt (s:=Ici (m+1)) (ordConnected_Ici) (f:=gap) ?_
      (show m+1∈Ici (m+1) from self_mem_Ici) (show j∈Ici (m+1) from mj.le) mj
    intro k _ hk _; change gap (k+1)<gap k; rw [step]
    have v := (anti (show m<k from hk)).trans_le atM
    simpa using mul_lt_mul_of_pos_left v (gp k)
  have nxt : gap (m+1)≤gap m := by rw [step]; simpa using mul_le_mul_of_nonneg_left atM (gp m).le
  have tie : gap (m+1)=gap m ↔ P m=Q m := by
    rw [step]; conv_lhs => rhs; rw [←mul_one (gap m)]
    rw [mul_right_inj' (gp m).ne']; exact div_eq_one_iff_eq (qp m).ne'
  refine ⟨m,(div_le_one (qp m)).mp atM,fun j jm => (one_lt_div (qp j)).mp (pre j jm),?_⟩
  intro k; rcases lt_trichotomy k m with l|e|g
  · exact ⟨(left _ l).le,by simp [(left _ l).ne,l.ne,show k≠m+1 by omega]⟩
  · subst k; simp
  · rcases Nat.eq_or_lt_of_le g with q|q
    · subst k; exact ⟨nxt,by simp [tie]⟩
    · have w := (right _ q).trans_le nxt; exact ⟨w.le,by simp [w.ne,Ne.symm g.ne,Ne.symm q.ne]⟩

end InformationTheory

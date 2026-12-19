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
open Set

/-- **The least separated pair of stop-loss readouts need not use both ends of the mass range.**
A two-point score law puts mass $p$ above a central cut. Keep the expected positive and
negative deviations from the cut fixed, but vary $p$ over an interior range $[P,Q]$.
An upper strike and a lower strike yield the positive-part means $A(p)=a(r-p)_+$ and
$B(p)=b(p-l)_+$. Here $l<r$ are the extinction and onset boundaries in mass coordinates
(the upper read vanishes at $r$, the lower read starts at $l$). Suppose $P<l<r$ and
$u=l+a(r-P)/b$ is strictly between $r$ and $Q$. With maximum absolute readout error, the
smallest separation per unit mass change is $a(r-P)/(u-P)$. The unique ordered pair
attaining it is $(P,u)$: its second member is interior, even though both probes are monotone.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.17, p. 668, poses a modulus-of-continuity estimation problem.
Proved here: the sharp two-strike separation and its complete equality set.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_stoploss_secant_floor (a b P Q l r : ℝ) (ap : 0 < a) (bp : 0 < b)
    (pl : P < l) (lr : l < r) (inside : r < l + a * (r - P) / b ∧ l + a * (r - P) / b < Q) :
    let u := l+a*(r-P)/b; let k := a*(r-P); let H := k/(u-P)
    let A := fun p : ℝ => a*max (r-p) 0; let B := fun p : ℝ => b*max (p-l) 0
    let R := fun p q => max (A p-A q) (B q-B p)/(q-p)
    IsLeast {v | ∃ p q : ℝ,P≤p ∧ p<q ∧ q≤Q ∧ R p q=v} H ∧
      ∀ p q : ℝ,P≤p → p<q → q≤Q → (R p q=H ↔ p=P ∧ q=u) := by
  intro u k H A B R; change r<u ∧ u<Q at inside
  have pr := pl.trans lr; have pu := pr.trans inside.1; have kp : 0<k := mul_pos ap (sub_pos.mpr pr)
  have den := sub_pos.mpr pu; have hp : 0<H := div_pos kp den
  have hk : H*(u-P)=a*(r-P) := div_mul_cancel₀ _ den.ne'
  have bk : b*(u-l)=a*(r-P) := by dsimp only [u]; field_simp; ring
  have ha : H<a := (div_lt_iff₀ den).mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right inside.1 _) ap)
  have hb : H<b := (div_lt_iff₀ den).mpr (by
    dsimp only [k]; nlinarith only [bk,mul_pos bp (sub_pos.mpr pl)])
  have above : 0<H*b+H*a-a*b := by
    apply pos_of_mul_pos_left (b:=u-P) _ den.le
    nlinarith only [congrArg (fun s : ℝ => b*s) hk,congrArg (fun s : ℝ => a*s) hk,
      congrArg (fun s : ℝ => a*s) bk,mul_pos (mul_pos ap bp) (sub_pos.mpr lr)]
  have cross p q (pL : p≤l) (rq : r≤q) : R p q=max (a*(r-p)) (b*(q-l))/(q-p) := by
    dsimp only [R,A,B]; rw [max_eq_left (sub_nonneg.mpr (pL.trans lr.le)),
      max_eq_right (sub_nonpos.mpr rq),max_eq_left (sub_nonneg.mpr (lr.le.trans rq)),
      max_eq_right (sub_nonpos.mpr pL)]; ring_nf
  have win : R P u=H := by rw [cross P u pl.le inside.1.le,bk,max_self]
  have pin p q (pp : P≤p) (pq : p<q) (le : R p q≤H) : p=P ∧ q=u := by
    have cut := (div_le_iff₀ (sub_pos.mpr pq)).mp le
    obtain ⟨left,right⟩ := max_le_iff.mp cut
    by_cases low : q≤r
    · dsimp only [A] at left; rw [max_eq_left (sub_nonneg.mpr (pq.le.trans low)),
        max_eq_left (sub_nonneg.mpr low)] at left
      exfalso; nlinarith only [left,mul_pos (sub_pos.mpr ha) (sub_pos.mpr pq)]
    by_cases high : l≤p
    · dsimp only [B] at right; rw [max_eq_left (sub_nonneg.mpr (high.trans pq.le)),
        max_eq_left (sub_nonneg.mpr high)] at right
      exfalso; nlinarith only [right,mul_pos (sub_pos.mpr hb) (sub_pos.mpr pq)]
    rw [cross p q (le_of_not_ge high) (le_of_not_ge low)] at le
    obtain ⟨j,m⟩ := max_le_iff.mp ((div_le_iff₀ (sub_pos.mpr pq)).mp le)
    have eq : p=P := by
      by_contra! ne; have more := lt_of_le_of_ne pp ne.symm
      have v : (H-a)*(p-P)≤H*(q-u) := by linarith only [hk,j]
      have w : (b-H)*(q-u)≤ -H*(p-P) := by linarith only [bk,hk,m]
      nlinarith only [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hb.le),
        mul_le_mul_of_nonneg_left w hp.le,mul_pos above (sub_pos.mpr more)]
    subst p; refine ⟨rfl,le_antisymm ?_ ?_⟩
    · apply (mul_le_mul_iff_right₀ (sub_pos.mpr hb)).mp; linarith only [hk,bk,m]
    · apply (mul_le_mul_iff_right₀ hp).mp; linarith only [hk,j]
  constructor
  · refine ⟨⟨P,u,le_rfl,pu,inside.2.le,win⟩,?_⟩; rintro _ ⟨p,q,pp,pq,_,rfl⟩
    by_contra! lt; obtain ⟨rfl,rfl⟩ := pin p q pp pq lt.le; exact lt.ne win
  · intro p q pp pq _; constructor
    · intro h; exact pin p q pp pq h.le
    · rintro ⟨rfl,rfl⟩; exact win

end InformationTheory

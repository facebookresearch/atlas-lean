/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The middle four players can keep adjacent partners only on a sharp qualifier window.**
Six independently successful players have strictly increasing chances $a$ through $f$.
Form three pairs. A pair qualifies when both members pass and its independent eligibility
coin succeeds, with the same coin probability $h$ for every pair. Maximize the chance
of exactly one qualifying pair. Write $t=1/(2h)$; after dropping a layout-independent
triple product and a positive scale, the score on pair products $x,y,z$ is $F$ below.
Of the fifteen possible layouts only four scores are needed to attain the maximum:
$ab,cd,ef$; $ad,bc,ef$; $af,bc,de$; and $af,be,cd$. In particular the third layout,
which pairs the extremes and leaves the middle four in adjacent pairs, is optimal
precisely when $af\le t\le bc$. If the weakest and strongest have product exceeding
$bc$, no eligibility setting can make this layout best. At strict interior settings it
beats the other three listed designs. Ties at either boundary are included. The score
comparison holds even without restricting the strengths to probabilities or $t$ to its
physical range; for the experiment use $0<a<\cdots<f<1$ and $t\ge1/2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent player and eligibility
draws. The four-layout envelope and middle-team pairing window are proved here. -/
theorem middle_qualifier_pairing_window (a b c d e f t : ℝ) (ab : a < b) (bc : b < c)
    (cd : c < d) (de : d < e) (ef : e < f) (pa : 0 < a) :
    let F := fun x y z : ℝ => t*(x+y+z)-(x*y+y*z+z*x)
    let block := fun x i j k l => [F x (i*j) (k*l),F x (i*k) (j*l),F x (i*l) (j*k)]
    let all := block (a*b) c d e f++block (a*c) b d e f++block (a*d) b c e f++
      block (a*e) b c d f++block (a*f) b c d e
    let A := F (a*b) (c*d) (e*f); let B := F (a*d) (b*c) (e*f)
    let E := F (a*f) (b*c) (d*e); let D := F (a*f) (b*e) (c*d)
    IsGreatest {z | z∈all} (max (max A B) (max E D)) ∧
      ((∀ z∈all,z≤E) ↔ a*f≤t ∧ t≤b*c) ∧ (a*f<t → t<b*c → A<E ∧ B<E ∧ D<E) := by
  intro F block all A B E D
  let M := max (max A B) (max E D)
  have exchange w x y z r (wx : w<x) (xy : x<y) (yz : y<z) :
      let l := F r (w*x) (y*z); let m := F r (w*y) (x*z); let n := F r (w*z) (x*y)
      m≤max l n := by
    intro l m n
    have one : l-m=(t-r)*(y-x)*(z-w) := by dsimp only [l,m,F]; ring
    have two : m-n=(t-r)*(z-y)*(x-w) := by dsimp only [m,n,F]; ring
    rcases le_total r t with low|high
    · exact (sub_nonneg.mp (one ▸ mul_nonneg
        (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr xy.le))
        (sub_nonneg.mpr (wx.trans (xy.trans yz)).le))).trans (le_max_left ..)
    · exact (sub_nonpos.mp (two ▸ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr high) (sub_nonneg.mpr yz.le))
        (sub_nonneg.mpr wx.le))).trans (le_max_right ..)
  have hAB : A-B=(t-e*f)*((d-b)*(c-a)) := by dsimp only [A,B,F]; ring
  have hBE : B-E=(t-b*c)*((f-d)*(e-a)) := by dsimp only [B,E,F]; ring
  have hED : E-D=(t-a*f)*((e-c)*(d-b)) := by dsimp only [E,D,F]; ring
  have ps : 0<(d-b)*(c-a) := mul_pos (by linarith) (by linarith)
  have qs : 0<(f-d)*(e-a) := mul_pos (by linarith) (by linarith)
  have rs : 0<(e-c)*(d-b) := mul_pos (by linarith) (by linarith)
  have scale : b*c<e*f := mul_lt_mul_of_pos_left (cd.trans (de.trans ef))
    (by linarith : 0<b) |>.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have va : A≤M := (le_max_left A B).trans (le_max_left ..)
  have vb : B≤M := (le_max_right A B).trans (le_max_left ..)
  have ve : E≤M := (le_max_left E D).trans (le_max_right ..)
  have vd : D≤M := (le_max_right E D).trans (le_max_right ..)
  let C := F (a*b) (c*f) (d*e)
  have vc : C≤M := by
    by_cases h : a*b≤t
    · have eq : A-C=(t-a*b)*((f-d)*(e-c)) := by dsimp only [A,C,F]; ring
      have prod : 0≤(f-d)*(e-c) := mul_nonneg (by linarith) (by linarith)
      exact (sub_nonneg.mp (eq ▸ mul_nonneg (sub_nonneg.mpr h) prod)).trans va
    · have h2 : t≤d*e := by
        have low : a*b<d*e := by gcongr <;> linarith
        exact (lt_of_not_ge h).le.trans low.le
      have eq : C-E=(t-d*e)*((f-b)*(c-a)) := by dsimp only [C,E,F]; ring
      exact (sub_nonpos.mp (eq ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2)
        (mul_nonneg (by linarith) (by linarith)))).trans ve
  have vabcedf : F (a*b) (c*e) (d*f)≤M := by
    have h := exchange c d e f (a*b) (by linarith) (by linarith) (by linarith)
    calc _=F (a*b) (c*e) (d*f) := rfl
         _≤_ := h.trans (max_le
           (show F (a*b) (c*d) (e*f)≤M by
             exact va)
           (show F (a*b) (c*f) (d*e)≤M by
             exact vc))
  have vacbdef : F (a*c) (b*d) (e*f)≤M := by
    have h := exchange a b c d (e*f) (by linarith) (by linarith) (by linarith)
    calc _=F (e*f) (a*c) (b*d) := by dsimp only [F]; ring
         _≤_ := h.trans (max_le
           (show F (e*f) (a*b) (c*d)≤M by
             convert va using 1; dsimp [A,B,C,D,E,F]; ring)
           (show F (e*f) (a*d) (b*c)≤M by
             convert vb using 1; dsimp [A,B,C,D,E,F]; ring))
  have vacbfde : F (a*c) (b*f) (d*e)≤M := by
    have h := exchange a b c f (d*e) (by linarith) (by linarith) (by linarith)
    calc _=F (d*e) (a*c) (b*f) := by dsimp only [F]; ring
         _≤_ := h.trans (max_le
           (show F (d*e) (a*b) (c*f)≤M by
             convert vc using 1; dsimp [A,B,C,D,E,F]; ring)
           (show F (d*e) (a*f) (b*c)≤M by
             convert ve using 1; dsimp [A,B,C,D,E,F]; ring))
  have vaebcdf : F (a*e) (b*c) (d*f)≤M := by
    have h := exchange a d e f (b*c) (by linarith) (by linarith) (by linarith)
    calc _=F (b*c) (a*e) (d*f) := by dsimp only [F]; ring
         _≤_ := h.trans (max_le
           (show F (b*c) (a*d) (e*f)≤M by
             convert vb using 1; dsimp [A,B,C,D,E,F]; ring)
           (show F (b*c) (a*f) (d*e)≤M by
             convert ve using 1; dsimp [A,B,C,D,E,F]; ring))
  have vaebfcd : F (a*e) (b*f) (c*d)≤M := by
    have h := exchange a b e f (c*d) (by linarith) (by linarith) (by linarith)
    calc _=F (c*d) (a*e) (b*f) := by dsimp only [F]; ring
         _≤_ := h.trans (max_le
           (show F (c*d) (a*b) (e*f)≤M by
             convert va using 1; dsimp [A,B,C,D,E,F]; ring)
           (show F (c*d) (a*f) (b*e)≤M by
             convert vd using 1; dsimp [A,B,C,D,E,F]; ring))
  have vafbdce : F (a*f) (b*d) (c*e)≤M := by
    have h := exchange b c d e (a*f) (by linarith) (by linarith) (by linarith)
    calc _=F (a*f) (b*d) (c*e) := rfl
         _≤_ := h.trans (max_le
           (show F (a*f) (b*c) (d*e)≤M by
             exact ve)
           (show F (a*f) (b*e) (c*d)≤M by
             exact vd))
  have vacbedf : F (a*c) (b*e) (d*f)≤M := by
    have h := exchange a b c e (d*f) (by linarith) (by linarith) (by linarith)
    calc _=F (d*f) (a*c) (b*e) := by dsimp only [F]; ring
         _≤_ := h.trans (max_le
           (show F (d*f) (a*b) (c*e)≤M by
             convert vabcedf using 1; dsimp [A,B,C,D,E,F]; ring)
           (show F (d*f) (a*e) (b*c)≤M by
             convert vaebcdf using 1; dsimp [A,B,C,D,E,F]; ring))
  have vadbfce : F (a*d) (b*f) (c*e)≤M := by
    have h := exchange a b d f (c*e) (by linarith) (by linarith) (by linarith)
    calc _=F (c*e) (a*d) (b*f) := by dsimp only [F]; ring
         _≤_ := h.trans (max_le
           (show F (c*e) (a*b) (d*f)≤M by
             convert vabcedf using 1; dsimp [A,B,C,D,E,F]; ring)
           (show F (c*e) (a*f) (b*d)≤M by
             convert vafbdce using 1; dsimp [A,B,C,D,E,F]; ring))
  have vaebdcf : F (a*e) (b*d) (c*f)≤M := by
    have h := exchange a c e f (b*d) (by linarith) (by linarith) (by linarith)
    calc _=F (b*d) (a*e) (c*f) := by dsimp only [F]; ring
         _≤_ := h.trans (max_le
           (show F (b*d) (a*c) (e*f)≤M by
             convert vacbdef using 1; dsimp [A,B,C,D,E,F]; ring)
           (show F (b*d) (a*f) (c*e)≤M by
             convert vafbdce using 1; dsimp [A,B,C,D,E,F]; ring))
  have vadbecf : F (a*d) (b*e) (c*f)≤M := by
    have h := exchange a b d e (c*f) (by linarith) (by linarith) (by linarith)
    calc _=F (c*f) (a*d) (b*e) := by dsimp only [F]; ring
         _≤_ := h.trans (max_le
           (show F (c*f) (a*b) (d*e)≤M by
             convert vc using 1; dsimp [A,B,C,D,E,F]; ring)
           (show F (c*f) (a*e) (b*d)≤M by
             convert vaebdcf using 1; dsimp [A,B,C,D,E,F]; ring))
  have bound z (hz : z∈all) : z≤M := by
    simp only [all,block,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have member : M∈all := by
    dsimp only [M]; rcases max_choice (max A B) (max E D) with h|h <;> rw [h]
    · rcases max_choice A B with h|h <;> rw [h] <;> simp [all,block,A,B]
    · rcases max_choice E D with h|h <;> rw [h] <;> simp [all,block,E,D]
  refine ⟨⟨member,fun _ h => bound _ h⟩,⟨?_,?_⟩,?_⟩
  · intro opt; have u := opt B (by simp [all,block,B]); have v := opt D (by simp [all,block,D])
    exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (hED ▸ sub_nonneg.mpr v) rs),
      sub_nonpos.mp (nonpos_of_mul_nonpos_left (hBE ▸ sub_nonpos.mpr u) qs)⟩
  · rintro ⟨lo,hi⟩ z hz; apply (bound z hz).trans; apply max_le
    · have be := sub_nonpos.mp (hBE ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) qs.le)
      exact max_le ((sub_nonpos.mp (hAB ▸ mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hi.trans scale.le)) ps.le)).trans be) be
    · exact max_le le_rfl (sub_nonneg.mp (hED ▸ mul_nonneg (sub_nonneg.mpr lo) rs.le))
  · intro lo hi; have be := sub_neg.mp (hBE ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hi) qs)
    exact ⟨(sub_neg.mp (hAB ▸ mul_neg_of_neg_of_pos (sub_neg.mpr (hi.trans scale)) ps)).trans be,
      be,sub_pos.mp (hED ▸ mul_pos (sub_pos.mpr lo) rs)⟩

end MathlibExt.Probability

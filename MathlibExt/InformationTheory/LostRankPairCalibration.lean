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

/-- **Losing a rank-pair audit changes the optimal cut design from thirds to quarters.**
Two uniform ranks may be identical, reflected about one half, or independent, with unknown
mixture weights. Each probe thresholds both ranks and records their joint lower-tail mass. After
interchanging ranks or reflecting both cuts, write them as $0\le a\le u$ with $a+u\le1$. The two
sensitivities relative to independence are $a(1-u)$ and $-au$. For two probes in increasing
order of $u$, use the absolute determinant of the sensitivity rows as the calibration area. Its
maximum is $1/27$, attained only by the two canonical probes $(1/3,1/3)$ and $(1/3,2/3)$. If one
of three probes may disappear, maximize the smallest surviving area instead. Its maximum is
$1/32$ and its only ordered canonical optimizer is $(1/4,1/4),(1/2,1/2),(1/4,3/4)$. Repeated
settings and endpoints are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, considers independent uniform measurements.
Proved here: the two optimal calibration designs for shared and reflected ranks.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem lost_rank_pair_calibration (a u b v c w : ℝ)
    (first : 0 ≤ a ∧ a ≤ u ∧ a + u ≤ 1)
    (next : 0 ≤ b ∧ b ≤ v ∧ b + v ≤ 1)
    (last : 0 ≤ c ∧ c ≤ w ∧ c + w ≤ 1) (order : u ≤ v ∧ v ≤ w) :
    let D:=fun a u b v : ℝ => |a*(1-u)*(-b*v)-(-a*u)*(b*(1-v))|
    let M:=min (D a u b v) (min (D b v c w) (D a u c w))
    D a u b v≤1/27 ∧ (D a u b v=1/27 ↔ a=1/3 ∧ u=1/3 ∧ b=1/3 ∧ v=2/3) ∧
      M≤1/32 ∧ (M=1/32 ↔ a=1/4 ∧ u=1/4 ∧ b=1/2 ∧ v=1/2 ∧ c=1/4 ∧ w=3/4) := by
  intro D M; obtain ⟨ap,au,aa⟩:=first; obtain ⟨bp,bv,bb⟩:=next; obtain ⟨cp,cw,cc⟩:=last
  obtain ⟨uv,vw⟩:=order
  have calcD x i y j (xp : 0≤x) (yp : 0≤y) (ij : i≤j) : D x i y j=x*y*(j-i) := by
    dsimp only [D]; rw [show x*(1-i)*(-y*j)-(-x*i)*(y*(1-j))= -(x*y*(j-i)) by ring,
      abs_neg,abs_of_nonneg (mul_nonneg (mul_nonneg xp yp) (sub_nonneg.mpr ij))]
  have de:=calcD a u b v ap bp uv; have dm:=calcD b v c w bp cp vw
  have df:=calcD a u c w ap cp (uv.trans vw)
  let d:=v-u; have dp : 0≤d := sub_nonneg.mpr uv
  have du : d≤1 := by dsimp [d]; linarith only [ap,au,bp,bb]
  have sum : a+b≤1-d := by dsimp [d]; linarith only [au,bb]
  have q1 : 4*a*b≤(1-d)^2 := by
    nlinarith only [sq_nonneg (a-b),pow_le_pow_left₀ (add_nonneg ap bp) sum 2]
  have q2 : (1-d)^2*d≤4/27 := by
    nlinarith only [mul_nonneg (by linarith only [du] : 0≤4-3*d) (sq_nonneg (3*d-1))]
  have bound : a*b*d≤1/27 := by nlinarith only [mul_le_mul_of_nonneg_right q1 dp,q2]
  have halfPair (x i y j : ℝ) (xp : 0≤x) (xi : x ≤ i) (yp : 0≤y) (yj : y≤j)
      (ij : i≤j) (jh : j≤1/2) :
      x*y*(j-i)≤1/32 ∧ (x*y*(j-i)=1/32 → x=1/4 ∧ i=1/4 ∧ y=1/2 ∧ j=1/2) := by
    have ip:=xp.trans xi; have jp:=yp.trans yj
    have a1:=mul_le_mul_of_nonneg_right (mul_le_mul xi yj yp ip) (sub_nonneg.mpr ij)
    have a2:=mul_nonneg jp (sq_nonneg (2*i-j)); have b3:=pow_le_pow_left₀ jp jh 3
    have bound' : x*y*(j-i)≤1/32 := by nlinarith only [a1,a2,b3]
    refine ⟨bound',?_⟩; intro eq
    have je : j=1/2 := by
      by_contra ne; have lt:=pow_lt_pow_left₀ (lt_of_le_of_ne jh ne) jp (by decide : 3≠0)
      nlinarith only [eq,a1,a2,lt]
    subst j
    have ie : i=1/4 := by
      by_contra ne; nlinarith only [eq,a1,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    subst i; have xe : x=1/4 := by nlinarith only [eq,mul_le_mul_of_nonneg_left yj xp,xi]
    subst x; exact ⟨rfl,rfl,by linarith only [eq],rfl⟩
  have collapse : M=min (a*b*(v-u)) (min (b*c*(w-v)) (a*c*(w-u))) := by simp only [M,de,dm,df]
  have leftB := halfPair a u b v ap au bp bv uv
  have rightB (h : 1/2≤v) : b*c*(w-v)≤1/32 ∧ (b*c*(w-v)=1/32 → c=1/4 ∧ w=3/4 ∧ b=1/2 ∧ v=1/2) := by
    have z:=halfPair c (1-w) b (1-v) cp (by linarith only [cc]) bp (by linarith only [bb])
      (by linarith only [vw]) (by linarith only [h])
    rw [show c*b*(1-v-(1-w))=b*c*(w-v) by ring] at z
    exact ⟨z.1,fun e => by obtain ⟨x,y,i,j⟩:=z.2 e; exact ⟨x,by linarith,i,by linarith⟩⟩
  have ml : M≤a*b*(v-u) := collapse ▸ min_le_left ..
  have mr : M≤b*c*(w-v) := collapse ▸ (min_le_right ..).trans (min_le_left ..)
  have mb : M≤1/32 :=
    (le_total v (1/2)).elim (fun h=>ml.trans (leftB h).1) (fun h=>mr.trans (rightB h).1)
  refine ⟨de ▸ bound,?_,mb,?_⟩
  · rw [de]; constructor
    · intro e; change a*b*d=1/27 at e; have tight : d=1/3 := by
        by_contra ne; have q:=mul_pos (by linarith only [du] : 0<4-3*d)
          (sq_pos_of_ne_zero (show 3*d-1≠0 by intro f; apply ne; linarith))
        nlinarith only [e,mul_le_mul_of_nonneg_right q1 dp,q]
      rw [tight] at e sum; have sqB:=pow_le_pow_left₀ (add_nonneg ap bp) sum 2
      have eq : a=b := by
        by_contra ne; nlinarith only [e,sqB,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      subst b
      have ae : a=1/3 := by nlinarith only [e,sum,mul_nonneg ap (by linarith only [sum] : 0≤1/3-a)]
      dsimp only [d] at tight
      exact ⟨ae,by linarith only [tight,bb,au,ae],ae,by linarith only [tight,bb,au,ae]⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; norm_num
  · constructor
    · intro e; have ve : v=1/2 := by
        rcases le_total v (1/2) with h|h
        · exact ((leftB h).2 (le_antisymm (leftB h).1 (e ▸ ml))).2.2.2
        · exact ((rightB h).2 (le_antisymm (rightB h).1 (e ▸ mr))).2.2.2
      have l:=(leftB ve.le).2 (le_antisymm (leftB ve.le).1 (e ▸ ml))
      have r:=(rightB ve.ge).2 (le_antisymm (rightB ve.ge).1 (e ▸ mr))
      exact ⟨l.1,l.2.1,l.2.2.1,ve,r.1,r.2.1⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; rw [collapse]; norm_num

end InformationTheory

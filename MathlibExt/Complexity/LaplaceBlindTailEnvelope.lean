/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

/-- **One folded tail deficit determines a sharp interval at every higher threshold.**
Use exponential units for nonnegative locations of a symmetric Laplace error with known positive
scale. Relative to the outer exponential tail, the scaled deficit at threshold $s$ is the mean
of $D_s(u)=(u-s)_+^2/(1+u^2)$ in the tail-weighted population. Fix $1<T<V<H$ and $T\le z\le H$.
For any finite mixture with nonnegative masses summing to one and locations in $[1,H]$, suppose
the lower reading is $D_T(z)$. The higher one lies between $D_V(z)$ and the value for a mixture
of $T,H$ with that lower reading. All intermediate readings occur using just $T,z,H$. In
particular the lower envelope is identically zero until the equivalent center reaches $V$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies iid coordinates on a finite alphabet
with positive masses. The folded Laplace deficit envelope is proved here. -/
theorem laplace_blind_tail_envelope (T V H z : ℝ) (pT : 1 < T) (TV : T < V)
    (VH : V < H) (hz : z ∈ Icc T H) :
    let D := fun s u : ℝ => (max 0 (u-s))^2/(1+u^2)
    let a := D T z; let ratio := (H-V)^2/(H-T)^2
    let table := fun (l m r : ℝ) => 0≤l ∧ 0≤m ∧ 0≤r ∧ l+m+r=1 ∧ m*a+r*D T H=a
    (∀ {I : Type} [Fintype I] (w x : I → ℝ),(∀ i,0≤w i ∧ x i∈Icc 1 H) →
      (∑ i,w i)=1 → (∑ i,w i*D T (x i))=a → (∑ i,w i*D V (x i))∈Icc (D V z) (ratio*a)) ∧
        ∀ y : ℝ,y∈Icc (D V z) (ratio*a) ↔ ∃ l m r,table l m r ∧ m*D V z+r*D V H=y := by
  intro D a ratio table
  have p := zero_lt_one.trans pT; have pv := p.trans TV; have th := TV.trans VH
  have den (x : ℝ) : 0<1+x^2 := by positivity
  have val (s u : ℝ) (h : s≤u) : D s u=(u-s)^2/(1+u^2) := by
    dsimp only [D]; rw [max_eq_right (sub_nonneg.mpr h)]
  have zero (s u : ℝ) (h : u≤s) : D s u=0 := by
    dsimp only [D]; rw [max_eq_left (sub_nonpos.mpr h)]; simp
  have nonneg s u : 0≤D s u := div_nonneg (sq_nonneg _) (den u).le
  have mono s (ps : 0<s) : MonotoneOn (D s) (Ici (0:ℝ)) := by
    intro x hx y hy xy; change 0≤x at hx; change 0≤y at hy
    by_cases lo : x≤s; · rw [zero _ _ lo]; exact nonneg _ _
    have sx := le_of_not_ge lo; have sy := sx.trans xy
    rw [val _ _ sx,val _ _ sy]; apply (div_le_div_iff₀ (den x) (den y)).mpr
    have prod := mul_nonneg (sub_nonneg.mpr xy) (add_nonneg
      (mul_nonneg (sub_nonneg.mpr sx) (by positivity : 0≤1+s*y))
      (mul_nonneg (sub_nonneg.mpr sy) (by positivity : 0≤1+s*x)))
    nlinarith only [prod]
  have pr : 0<ratio := div_pos (sq_pos_of_pos (sub_pos.mpr VH)) (sq_pos_of_pos (sub_pos.mpr th))
  have upper u (hu : u≤H) : D V u≤ratio*D T u := by
    by_cases low : u≤V; · rw [zero _ _ low]; exact mul_nonneg pr.le (nonneg _ _)
    have vu := le_of_not_ge low; have tu := TV.le.trans vu
    have v : (u-V)*(H-T)≤(H-V)*(u-T) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr TV).le]
    have sq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr vu) (sub_pos.mpr th).le) v 2
    rw [val _ _ vu,val _ _ tu]; dsimp only [ratio]
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right (den u),div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr th))).mpr; nlinarith only [sq]
  have exactH : ratio*D T H=D V H := by
    rw [val _ _ th.le,val _ _ VH.le]; dsimp only [ratio]; field_simp [(sub_pos.mpr th).ne']
  have pH : 0<D T H := by rw [val _ _ th.le]; exact div_pos (sq_pos_of_pos (sub_pos.mpr th)) (den H)
  have za : a≤D T H := mono _ p (p.le.trans hz.1) (p.trans th).le hz.2
  have major : D V z≤ratio*a := upper _ hz.2
  have lowbound {I : Type} [Fintype I] (w x : I → ℝ) (hw : ∀ i,0≤w i ∧ x i∈Icc 1 H)
      (mass : ∑ i,w i=1) (avg : ∑ i,w i*D T (x i)=a) : D V z≤∑ i,w i*D V (x i) := by
    by_cases low : z≤V
    · rw [zero _ _ low]; exact sum_nonneg fun i _ => mul_nonneg (hw i).1 (nonneg _ _)
    have vz := lt_of_not_ge low; have tz := TV.trans vz; have pz := pv.trans vz
    let s := (z-V)*(1+V*z)/((z-T)*(1+T*z))
    have pp : 0<(z-T)*(1+T*z) := mul_pos (sub_pos.mpr tz) (by positivity)
    have ps : 0<s := div_pos (mul_pos (sub_pos.mpr vz) (by positivity)) pp
    have line u (vu : V≤u) : D V z+s*(D T u-D T z)≤D V u := by
      rw [val _ _ vz.le,val _ _ (TV.le.trans vu),val _ _ tz.le,val _ _ vu]
      have eq : (u-V)^2/(1+u^2)-((z-V)^2/(1+z^2)+s*((u-T)^2/(1+u^2)-(z-T)^2/(1+z^2)))=
          (V-T)*(1+V*T)*(u-z)^2/((z-T)*(1+T*z)*(1+u^2)) := by
        dsimp only [s]; field_simp [(sub_pos.mpr tz).ne',(by positivity : 1+T*z≠0),
          (den u).ne',(den z).ne']; ring
      apply sub_nonneg.mp; rw [eq]; positivity
    have every i : D V z+s*(D T (x i)-a)≤D V (x i) := by
      by_cases v : V≤x i; · exact line _ v
      have xv := le_of_not_ge v; have q := mono _ p (zero_le_one.trans (hw i).2.1) pv.le xv
      have e := line V le_rfl; rw [zero _ _ le_rfl] at e; rw [zero _ _ xv]
      dsimp only [a]; linarith only [e,mul_le_mul_of_nonneg_left q ps.le]
    have e := sum_le_sum (s := (univ : Finset I)) fun i _ => mul_le_mul_of_nonneg_left (every i)
      (hw i).1
    have expand i : w i*(D V z+s*(D T (x i)-a))=w i*(D V z-s*a)+s*(w i*D T (x i)) := by ring
    simp_rw [expand] at e; rw [sum_add_distrib,←sum_mul,←mul_sum,mass,one_mul,avg] at e
    linarith only [e]
  constructor
  · intro I f w x hw unit avg; refine ⟨lowbound w x hw unit avg,?_⟩
    have h := sum_le_sum (s := (univ : Finset I)) fun i _ => mul_le_mul_of_nonneg_left (upper _
      (hw i).2.2) (hw i).1
    rw [←avg,mul_sum]; exact h.trans_eq (sum_congr rfl (fun i _ => by ring))
  · intro y; constructor
    · rintro ⟨lo,hi⟩; let q := a/D T H
      have q0 : 0≤q := div_nonneg (nonneg _ _) pH.le; have q1 : q≤1 := (div_le_one pH).mpr za
      have qa : q*D T H=a := div_mul_cancel₀ _ pH.ne'
      have qb : q*D V H=ratio*a := by rw [←exactH,←qa]; ring
      by_cases same : D V z=ratio*a
      · exact ⟨0,1,0,⟨le_rfl,zero_le_one,le_rfl,by ring,by ring⟩,by linarith only [same,lo,hi]⟩
      let t := (y-D V z)/(ratio*a-D V z); have price := sub_pos.mpr (lt_of_le_of_ne major same)
      have t0 : 0≤t := div_nonneg (sub_nonneg.mpr lo) price.le
      have t1 : t≤1 := (div_le_one price).mpr (by linarith only [hi])
      have ty : t*(ratio*a-D V z)=y-D V z := div_mul_cancel₀ _ price.ne'
      refine ⟨t*(1-q),1-t,t*q,⟨mul_nonneg t0 (sub_nonneg.mpr q1),sub_nonneg.mpr t1,
        mul_nonneg t0 q0,by ring,by linear_combination t*qa⟩,by linear_combination t*qb+ty⟩
    · rintro ⟨l,m,r,⟨pl,pm,pr,tot,ea⟩,ey⟩
      let w : Fin 3 → ℝ := ![l,m,r]; let x : Fin 3 → ℝ := ![T,z,H]
      have mem i : 0≤w i ∧ x i∈Icc 1 H := by
        fin_cases i <;> simp [w,x,pl,pm,pr,pT.le,pT.le.trans hz.1,th.le,hz.2,pT.le.trans th.le]
      have a1 : ∑ i,w i=1 := by simpa [w,Fin.sum_univ_succ,add_assoc] using tot
      have a2 : ∑ i,w i*D T (x i)=a := by simpa [w,x,Fin.sum_univ_succ,zero _ _ le_rfl] using ea
      have low : D V z≤y := by
        simpa [w,x,Fin.sum_univ_succ,zero _ _ TV.le,ey] using lowbound w x mem a1 a2
      refine ⟨low,?_⟩; rw [←ey,←ea,←exactH]; nlinarith only [mul_le_mul_of_nonneg_left major pm]

end MathlibExt.Probability

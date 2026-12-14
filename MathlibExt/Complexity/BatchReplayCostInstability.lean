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
open Filter Set Topology Finset

/-- **Two batch audits pin the cheapest replay law but cannot stabilize its mean cost.**
A transaction of length $j$ succeeds only if its $j$ independent checks pass, each with
probability $q$. Keep the length when replaying it. The single- and double-pass audit
readings are the first two moments of $q^j$, whereas mean attempts until success are
the mean of $1/q^j$. Suppose the audit readings come from positive masses $a,b,c$ on
lengths $0,k,k+1$, with $k\ge1$. Fix a positive extra mean replay cost. With those audits fixed,
one can realize the extra cost by tiny changes to the three masses and one distant
length $N$. At that cap this construction minimizes the total probability assigned to
*any* lengths outside the original three, among all calibrated laws attaining the new
cost. Thus a vanishing fraction of unexpected transaction lengths suffices even under
an optimal contamination audit. The proof compares all intermediate lengths, not just
perturbations supported on a specified four-point set. A zero-length transaction always passes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent checks and replays at fixed
length. The exact least probability on unexpected lengths for calibrated high-cost laws is
proved here. -/
theorem batch_replay_cost_instability (k : ℕ) (pk : 0 < k) (q a b c : ℝ)
    (hq : q ∈ Ioo (0 : ℝ) 1) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (unit : a + b + c = 1) :
    let y := q^k; let z := q^(k+1)
    let u := a+b*y+c*z; let v := a+b*y^2+c*z^2; let M := a+b/y+c/z
      ∀ d>0,∀ e>0,∀ H : ℕ,∃ N>H, k+1<N ∧ ∃ A B C t : ℝ,0<A ∧ 0<B ∧ 0<C ∧ 0<t ∧
        |A-a|<e ∧ |B-b|<e ∧ |C-c|<e ∧ t<e ∧ A+B+C+t=1 ∧
        A+B*y+C*z+t*q^N=u ∧ A+B*y^2+C*z^2+t*(q^N)^2=v ∧ A+B/y+C/z+t/q^N=M+d ∧
        ∀ {I : Type} [Fintype I] (w : I → ℝ) (n : I → ℕ),(∀ i,0≤w i ∧ n i≤N) →
          (∑ i,w i)=1 → (∑ i,w i*q^(n i))=u → (∑ i,w i*(q^(n i))^2)=v →
          (∑ i,w i/q^(n i))=M+d → t≤∑ i,if n i=0 ∨ n i=k ∨ n i=k+1 then 0 else w i := by
  classical
  intro y z u v M; have pos := hq.1; have uq := hq.2
  have py : 0<y := pow_pos pos _; have pz : 0<z := pow_pos pos _
  have yu : y<1 := pow_lt_one₀ pos.le uq pk.ne'
  have zy : z<y := pow_right_strictAnti₀ pos uq (Nat.lt_succ_self k)
  have zu := zy.trans yu
  let Q := fun x : ℝ => (x^2-(1+y+z)*x+(y+z+y*z))/(y*z)
  have gap x (px : 0<x) : 1/x-Q x=(1-x)*(x-y)*(x-z)/(x*y*z) := by
    dsimp only [Q]; field_simp [px.ne',py.ne',pz.ne']; ring
  have exacts : Q 1=1 ∧ Q y=1/y ∧ Q z=1/z := by
    constructor
    · have h := gap 1 (by norm_num); simp at h; linarith only [h]
    · constructor
      · have h := gap y py; rw [sub_self,mul_zero,zero_mul,zero_div] at h; linarith only [h]
      · have h := gap z pz; rw [sub_self,mul_zero,zero_div] at h; linarith only [h]
  let loss := fun j : ℕ => 1/q^j-Q (q^j)
  let limit := ∑ i∈Finset.range (k+2),max 0 (loss i)
  have inc (i j : ℕ) (ki : k+1 < i) (ij : i < j) : loss i<loss j := by
    have anti := pow_right_strictAnti₀ pos uq
    let A := q^i; let B := q^j
    have ba : B<A := anti ij; have az : A<z := anti ki
    have bp : 0<B := pow_pos pos _; have ap : 0<A := pow_pos pos _
    have up := az.trans zu; have yp := az.trans zy
    have prod : (1-A)*(y-A)*(z-A)<(1-B)*(y-B)*(z-B) := by
      gcongr
    dsimp only [loss]; rw [gap _ ap,gap _ bp]
    have aux := (div_lt_div_iff₀ (mul_pos (mul_pos ap py) pz) (mul_pos (mul_pos bp py) pz)).mpr
      (show ((1-A)*(y-A)*(z-A))*(B*y*z)<((1-B)*(y-B)*(z-B))*(A*y*z) from
        (mul_lt_mul_of_pos_right prod (mul_pos (mul_pos bp py) pz)).trans_le
          (mul_le_mul_of_nonneg_left (by gcongr)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))))
    convert aux using 1 <;> ring
  have cost {I : Type} [Fintype I] (w : I → ℝ) (n : I → ℕ) (norm : (∑ i,w i)=1)
      (audit1 : (∑ i,w i*q^(n i))=u) (audit2 : (∑ i,w i*(q^(n i))^2)=v) :
      (∑ i,w i/q^(n i))-M=∑ i,w i*loss (n i) := by
    have baseline : (∑ i,w i*Q (q^(n i)))=M := by
      let h := (y*z)⁻¹; let g := 1+y+z; let f := y+z+y*z
      have term i : w i*Q (q^(n i))=(w i*(q^(n i))^2-g*(w i*q^(n i))+w i*f)*h := by
        dsimp [Q,h,g,f]; ring
      simp_rw [term]
      rw [←sum_mul,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,norm,audit1,audit2]
      have old : a*Q 1+b*Q y+c*Q z=M := by rw [exacts.1,exacts.2.1,exacts.2.2]; dsimp only [M]; ring
      rw [←old]; dsimp only [v,u,Q,h,g,f]
      linear_combination -(y+z+y*z)*(y*z)⁻¹*unit
    dsimp only [loss]; simp_rw [mul_sub,←mul_div_assoc,mul_one]; rw [sum_sub_distrib,baseline]
  intro d pd e pe H
  let u0 := fun x => -(y-x)*(z-x)/((1-y)*(1-z))
  let u1 := fun x => (1-x)*(z-x)/((1-y)*(y-z))
  let u2 := fun x => -(1-x)*(y-x)/((1-z)*(y-z))
  let g := fun x => d*x*y*z/((1-x)*(y-x)*(z-x))
  have den (x : ℝ) (hx : x<z) :=
    mul_pos (mul_pos (sub_pos.mpr (hx.trans zu)) (sub_pos.mpr (hx.trans zy))) (sub_pos.mpr hx)
  have cg : ContinuousAt g 0 := by dsimp [g]; fun_prop (disch := positivity)
  have c0 : ContinuousAt u0 0 := by dsimp [u0]; fun_prop
  have c1 : ContinuousAt u1 0 := by dsimp [u1]; fun_prop
  have c2 : ContinuousAt u2 0 := by dsimp [u2]; fun_prop
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one pos.le uq
  have negligible (h : ℝ → ℝ) (ch : ContinuousAt h 0) :
      Tendsto (fun n : ℕ => g (q^n)*h (q^n)) atTop (𝓝 0) := by
    simpa [Function.comp_def,g] using ((cg.mul ch).tendsto.comp lim)
  let E := min e (min a (min b c)); have pE : 0<E := lt_min pe (lt_min pa (lt_min pb pc))
  have tiny h (ch : ContinuousAt h 0) := (Metric.tendsto_nhds.mp (negligible h ch) E pE)
  have zeroAt : ContinuousAt (fun x => 1-x*Q x-limit*x) 0 := by dsimp [Q]; fun_prop
  have high := (zeroAt.tendsto.comp lim).eventually_const_lt (show (0:ℝ)<1-0*Q 0-limit*0 by simp)
  obtain ⟨N,big,nh,lo,ta,tb,tc,td⟩ := (high.and
    ((eventually_gt_atTop H).and ((eventually_gt_atTop (k+1)).and
    ((tiny u0 c0).and ((tiny u1 c1).and ((tiny u2 c2).and
      (tiny _ (continuousAt_const (y:=(1:ℝ)))))))))).exists
  let x := q^N; have px : 0<x := pow_pos pos _; have xz : x<z := pow_right_strictAnti₀ pos uq lo
  change dist (g x*u0 x) 0<E at ta; change dist (g x*u1 x) 0<E at tb
  change dist (g x*u2 x) 0<E at tc; change dist (g x*1) 0<E at td
  simp only [Real.dist_eq,sub_zero,mul_one] at ta tb tc td
  have pG : 0<g x := div_pos (by dsimp only [x]; positivity) (den x xz)
  have e1 : E≤e := min_le_left ..; have em : E≤min a (min b c) := min_le_right ..
  have one v z (le : E≤v) (small : |z|<E) : 0<v+z ∧ |v+z-v|<e := by
    have h := (abs_lt.mp small).1
    exact ⟨by linarith,by simpa only [add_sub_cancel_left] using small.trans_le e1⟩
  have aa := one _ _ (em.trans (min_le_left ..)) ta
  have bb := one _ _ (em.trans ((min_le_right ..).trans (min_le_left ..))) tb
  have cc := one _ _ (em.trans ((min_le_right ..).trans (min_le_right ..))) tc
  refine ⟨N,nh,lo,a+g x*u0 x,b+g x*u1 x,c+g x*u2 x,g x,aa.1,bb.1,cc.1,pG,
    aa.2,bb.2,cc.2,?_,?_,?_,?_,?_,?_⟩
  · simpa only [abs_of_pos pG] using td.trans_le e1
  · have zero : u0 x+u1 x+u2 x+1=0 := by dsimp [u0,u1,u2]; field_simp; ring
    linear_combination unit+(g x)*zero
  · have zero : u0 x+u1 x*y+u2 x*z+x=0 := by dsimp [u0,u1,u2]; field_simp; ring
    dsimp only [u]; change _+g x*x=_; linear_combination (g x)*zero
  · have zero : u0 x+u1 x*y^2+u2 x*z^2+x^2=0 := by dsimp [u0,u1,u2]; field_simp; ring
    dsimp only [v]; change _+g x*x^2=_; linear_combination (g x)*zero
  · dsimp only [M]; change _+g x/x=_; dsimp only [g,u0,u1,u2]
    field_simp [px.ne',py.ne',pz.ne',(sub_pos.mpr yu).ne',(sub_pos.mpr zu).ne',
      (sub_pos.mpr zy).ne',
      (sub_pos.mpr xz).ne',(sub_pos.mpr (xz.trans zy)).ne',(sub_pos.mpr (xz.trans zu)).ne']; ring
  · intro I inst w n box mass mean second price
    have high : limit<loss N := by
      change 0<1-x*Q x-limit*x at big; change limit<1/x-Q x
      have h := (lt_div_iff₀ px).mpr (show (limit+Q x)*x<1 by linarith only [big]); linarith
    have pre j (hj : j<k+2) : loss j≤limit :=
      (le_max_right ..).trans (single_le_sum (fun i _ => le_max_left 0 (loss i)) (mem_range.mpr hj))
    have cap j (jn : j≤N) : loss j≤loss N := by
      by_cases early : j<k+2
      · exact (pre j early).trans high.le
      · rcases eq_or_lt_of_le jn with eq|lt
        · rw [eq]
        · exact (inc j N (by omega) lt).le
    have zero j (hj : j=0 ∨ j=k ∨ j=k+1) : loss j=0 := by
      rcases hj with h|h|h <;> subst j
      · simp [loss,exacts.1]
      · change 1/y-Q y=0; rw [exacts.2.1,sub_self]
      · change 1/z-Q z=0; rw [exacts.2.2,sub_self]
    have bound := sum_le_sum (s:=univ) (f:=fun i => w i*loss (n i))
      (g:=fun i => (if n i=0 ∨ n i=k ∨ n i=k+1 then 0 else w i)*loss N) (fun i _ => by
        split_ifs with old
        · rw [zero _ old,mul_zero,zero_mul]
        · exact mul_le_mul_of_nonneg_left (cap _ (box i).2) (box i).1)
    rw [←sum_mul,←cost _ _ mass mean second,price,add_sub_cancel_left] at bound
    have gp : g x*loss N=d := by
      dsimp only [loss]; rw [gap _ px]
      dsimp [g]; field_simp [px.ne',py.ne',pz.ne',(sub_pos.mpr xz).ne',
        (sub_pos.mpr (xz.trans zy)).ne',(sub_pos.mpr (xz.trans zu)).ne']; ring
    rw [←gp] at bound
    have non : 0≤limit := sum_nonneg fun i _ => le_max_left 0 (loss i)
    exact (mul_le_mul_iff_left₀ (non.trans_lt high)).mp bound

end MathlibExt.Probability

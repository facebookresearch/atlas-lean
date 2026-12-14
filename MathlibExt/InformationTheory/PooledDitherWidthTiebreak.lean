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

private noncomputable def ditherRisk (c g w x : ℝ) :=
  let m := min 1 (x/w)
  g^2*(c+(1-c)*m^2)-2*g*x*m+x^2

private theorem dither_bounds {c g w R : ℝ} (pw : 0 < w) (uw : w ≤ 1) :
    (∀ x∈Set.Icc (0:ℝ) 1,ditherRisk c g w x≤R) ↔
      c*g^2≤R ∧ (w-g)^2≤R ∧ (1-g)^2≤R := by
  have high (x : ℝ) (wx : w≤x) : ditherRisk c g w x=(x-g)^2 := by
    dsimp [ditherRisk]; rw [min_eq_left ((one_le_div pw).mpr wx)]; ring
  constructor
  · intro le; have z := le 0 ⟨le_rfl,zero_le_one⟩
    have z0 : g^2*c≤R := by simpa [ditherRisk] using z
    exact ⟨by linarith only [z0],high w le_rfl ▸ le w ⟨pw.le,uw⟩,
      high 1 uw ▸ le 1 ⟨zero_le_one,le_rfl⟩⟩
  · rintro ⟨z,l,r⟩ x hx; rcases le_total x w with h|h
    · let u := (x/w)^2
      have pos : 0≤u := sq_nonneg _
      have bound : u≤1 := by
        have s := (div_le_one pw).mpr h; have d := div_nonneg hx.1 pw.le
        dsimp [u]; nlinarith only [mul_self_le_mul_self d s]
      have eqn : ditherRisk c g w x = (1-u)*(c*g^2)+u*(w-g)^2 := by
        dsimp [ditherRisk,u]; rw [min_eq_right ((div_le_one pw).mpr h)]; field_simp; ring
      rw [eqn]; nlinarith only [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr bound),
        mul_le_mul_of_nonneg_left l pos]
    · rw [high x h]; rcases le_total x g with s|s
      · nlinarith only [l,mul_self_le_mul_self (sub_nonneg.mpr s) (show g-x≤g-w by linarith)]
      · nlinarith only [r,mul_self_le_mul_self (sub_nonneg.mpr s) (show x-g≤1-g by linarith [hx.2])]

/-- **Average loss selects one dither width among the worst-case optima.**
Estimate an input in $[-1,1]$ by multiplying the mean of $N\ge2$ threshold signs by a real gain.
Thresholds are uniform on $[-w,w]$, $0<w\le1$. With probability $r\in(0,1)$ all signs share
one threshold, otherwise they use independent thresholds. Put $c=r+(1-r)/N$ and $s=\sqrt c$.
Worst squared risk is minimized at gain $G=1/(1+s)$ and exactly the widths $2G-1\le w\le1$.
The best worst risk is $cG^2$. Among those simultaneous minimizers the uniform-input average
risk is uniquely minimized at width $1-s$; its excess is $G(w-1+s)^2/3$. By symmetry, risks
for nonnegative inputs suffice.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §24.1, pp. 477–479, for scalar reconstruction and squared distortion.
Proved here: all worst-case widths and the average-risk selection for shared threshold signs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pooled_dither_width_tiebreak (n : ℕ) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let N : ℝ := n+2; let c := r+(1-r)/N; let s := Real.sqrt c
    let G := 1/(1+s); let k := 1-s; let R := c*G^2
    let loss := fun (g w x : ℝ) =>
      let t := min 1 (x/w)
      g^2*(c+(1-c)*t^2)-2*g*x*t+x^2
    let mean := fun (g w : ℝ) => 1/3 + g^2*(1-(1-c)*2*w/3)-g*(1-w^2/3)
    0<k ∧ 2*G-1≤k ∧ k≤1 ∧
      (∀ g w : ℝ, 0<w → w≤1 → ((∀ x∈Set.Icc (0:ℝ) 1,loss g w x≤R) ↔
        g=G ∧ 2*G-1≤w)) ∧
      loss G k 0=R ∧ ∀ w : ℝ, mean G w-mean G k=G*(w-k)^2/3 ∧
        (mean G w=mean G k ↔ w=k) := by
  let N : ℝ := n+2; let c := r+(1-r)/N; let s := Real.sqrt c; let G := 1/(1+s); let k := 1-s
  have n1 : 1<N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have pn : 0<N := by linarith
  have pc : 0<c := add_pos_of_nonneg_of_pos hr.1.le (div_pos (sub_pos.mpr hr.2) pn)
  have cu : c<1 := by
    dsimp [c]
    have less : 1-r<(1-r)*N := by nlinarith only [mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr n1)]
    have e := (div_lt_iff₀ pn).mpr less; linarith only [e]
  have ps : 0<s := Real.sqrt_pos.mpr pc; have sc : s^2=c := Real.sq_sqrt pc.le
  have su : s<1 := by nlinarith only [ps,cu,sc,sq_nonneg (s-1)]
  have den : 0<1+s := by linarith
  have pg : 0<G := div_pos zero_lt_one den
  have unit : G*(1+s)=1 := div_mul_cancel₀ _ den.ne'
  have rem : 1-G=s*G := by linarith only [unit]
  have gu : G<1 := by nlinarith only [rem,mul_pos ps pg]
  have level : (1-G)^2=c*G^2 := by rw [rem,mul_pow,sc]
  have middle : G*(1-c)=k := by
    dsimp [k]; rw [← sc]; linear_combination (1-s)*unit
  have lower : 2*G-1≤k := by
    dsimp [k,G]; rw [le_sub_iff_add_le]; field_simp
    nlinarith [mul_nonneg ps.le (sub_nonneg.mpr su.le)]
  have fit (g w : ℝ) (pw : 0<w) (wu : w≤1) :
      (∀ x ∈ Set.Icc (0:ℝ) 1,ditherRisk c g w x≤c*G^2) ↔ g=G ∧ 2*G-1≤w := by
    rw [dither_bounds pw wu]; constructor
    · rintro ⟨a,b,d⟩
      have gs := (mul_le_mul_iff_right₀ pc).mp a
      rw [← level] at d b
      have gl : G≤g := by
        by_contra! less; nlinarith only [d,mul_self_lt_mul_self (sub_pos.mpr gu).le
          (show 1-G<1-g by linarith)]
      have gg : g=G := by
        by_contra ne
        nlinarith only [gs,mul_self_lt_mul_self pg.le (lt_of_le_of_ne gl (Ne.symm ne))]
      refine ⟨gg,?_⟩; rw [gg] at b
      by_contra! bad; nlinarith only [b,mul_self_lt_mul_self (sub_pos.mpr gu).le
        (show 1-G<G-w by linarith)]
    · rintro ⟨rfl,lb⟩; rw [← level]
      exact ⟨le_rfl,by nlinarith only [mul_nonneg (sub_nonneg.mpr wu) (show 0≤1+w-2*G by linarith)],
        le_rfl⟩
  dsimp only
  refine ⟨sub_pos.mpr su,lower,by change k≤1; dsimp [k]; linarith,fit,?_,?_⟩
  · change ditherRisk c G k 0=c*G^2; simp [ditherRisk,mul_comm]
  · intro w; change _ = G*(w-k)^2/3 ∧ (_ ↔ w=k)
    have diff : (1/3 + G^2*(1-(1-c)*2*w/3)-G*(1-w^2/3))-
      (1/3 + G^2*(1-(1-c)*2*k/3)-G*(1-k^2/3))=G*(w-k)^2/3 := by
      linear_combination -(2*G*(w-k)/3)*middle
    refine ⟨diff,⟨?_,?_⟩⟩
    · intro e; change 1/3+G^2*(1-(1-c)*2*w/3)-G*(1-w^2/3)=_ at e
      have z : G*(w-k)^2=0 := by linarith only [diff,e]
      simpa [pg.ne',sub_eq_zero] using z
    · rintro rfl; rfl

end InformationTheory

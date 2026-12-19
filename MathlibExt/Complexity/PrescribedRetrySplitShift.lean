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

private noncomputable def scale (i : ℕ) : ℝ := (1/2:ℝ)^i

private theorem scalePos (i : ℕ) : 0<scale i := pow_pos (by norm_num) _

private theorem scaleAnti : StrictAnti scale := pow_right_strictAnti₀ (by norm_num) (by norm_num)

private noncomputable def risk (a : ℝ) (t i : ℕ) :=
  scale t * ((1+a*scale i)*(1+scale (2*(t-i))))/(2*(1+a))

/-- **One extra attempt changes arms at any prescribed two-to-one budget.**
Each of two sources draws its own hidden type once. Attempts are independent given the
sources' types. The first source's miss probabilities are $1/2$ and $1/4$, with odds
$a$ for the faster type; the second has miss probabilities $1/2$ and $1/8$ with equal
type weights. For every $K\ge1$, the first source's odds can be chosen so that at every
budget $3k$, $k\ge1$, the best split for avoiding an all-miss run assigns $2k$ attempts
to the first source before $K$, and $2k+1$ after $K$. Exactly those two splits tie at
$K$. With $i$ attempts on the first source, $R(i)$ is the all-miss probability. Every
split below $2k$ loses strictly to $2k$, and every feasible split above $2k+1$ loses
strictly to $2k+1$. Only the prior odds vary; the four conditional rates stay fixed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent draws conditional on the
two hidden types. The prescribed shift and classification of all best splits are proved here. -/
theorem prescribed_retry_split_shift (K : ℕ) (hK : 0 < K) : ∃ a ∈ Set.Ioc (6:ℝ) 12,
    ∀ k : ℕ,0<k → let R := fun i : ℕ => (1/2:ℝ)^(3*k)*
      ((1+a*(1/2:ℝ)^i)*(1+(1/2:ℝ)^(2*(3*k-i))))/(2*(1+a))
      (∀ i < 2*k,R (2*k)<R i) ∧ (∀ i≤3*k,2*k+1 < i → R (2*k+1)<R i) ∧
      (R (2*k)<R (2*k+1) ↔ k<K) ∧ (R (2*k)=R (2*k+1) ↔ k=K) ∧
      (R (2*k+1)<R (2*k) ↔ K<k) := by
  have small (h : ℕ) (pos : 0<h) : scale (2*h)≤1/4 := by
    have le := scaleAnti.antitone (show 2≤2*h by omega)
    norm_num [scale] at le ⊢; exact le
  let t := scale (2*K); let a := 3/(1/2-t)
  have pt : 0<t := scalePos _; have ht : t≤1/4 := small K hK
  have den : 0<1/2-t := by linarith
  have eq : a*(1/2-t)=3 := div_mul_cancel₀ _ den.ne'
  have pa : 0<a := div_pos (by norm_num) den
  have low : 6<a := by dsimp only [a]; apply (lt_div_iff₀ den).mpr; linarith
  have up : a≤12 := by dsimp only [a]; apply (div_le_iff₀ den).mpr; linarith
  refine ⟨a,⟨low,up⟩,?_⟩; intro k pos R
  let r := scale (2*k); let X := fun i => r/scale i
  let F := fun x : ℝ => (1+a*r/x)*(1+r*x^2)
  let v := scale (3*k)/(2*(1+a))
  have pr : 0<r := scalePos _; have hr : r≤1/4 := small k pos
  have pv : 0<v := div_pos (scalePos _) (by positivity)
  have px i : 0<X i := div_pos pr (scalePos _)
  have mono : StrictMono X := fun i j ij => div_lt_div_of_pos_left pr (scalePos j) (scaleAnti ij)
  have x0 : X (2*k)=1 := div_self pr.ne'
  have x1 : X (2*k+1)=2 := by
    dsimp only [X,r,scale]; rw [pow_succ]; field_simp
  have model i (hi : i≤3*k) : R i=v*F (X i) := by
    have id : scale (2*(3*k-i))*scale i^2=r^3 := by
      dsimp only [scale,r]; rw [←pow_mul,←pow_add,←pow_mul]; congr 1; omega
    have fi : scale i≠0 := (scalePos i).ne'; have fr : r≠0 := pr.ne'
    have f : a*r/(r/scale i)=a*scale i := by field_simp
    have h : r*(r/scale i)^2=scale (2*(3*k-i)) := by field_simp; linarith only [id]
    change risk a (3*k) i=_; dsimp only [risk,v,F,X]; rw [f,h]; ring
  have m0 := model (2*k) (by omega); rw [x0] at m0
  have m1 := model (2*k+1) (by omega); rw [x1] at m1
  have diff : F 2-F 1=a*r*(r-t) := by dsimp only [F]; linear_combination -r*eq
  have cf : R (2*k+1)-R (2*k)=v*(a*r)*(r-t) := by rw [m1,m0]; linear_combination v*diff
  have pp : 0<v*(a*r) := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi; have lt : X i<1 := x0 ▸ mono hi; have xpos := px i
    have rem : 0<a-(X i)*(X i+1)-a*r*(X i) := by
      have h := mul_le_mul_of_nonneg_left hr pa.le
      have b := mul_le_of_le_one_right (show 0≤a*r by positivity) lt.le
      have c := mul_le_mul lt.le (show X i+1≤2 by linarith) (by positivity) (by norm_num)
      linarith
    have ex : (F (X i)-F 1)*X i=(1-X i)*r*(a-X i*(X i+1)-a*r*X i) := by
      dsimp only [F]; field_simp; ring
    rw [m0,model i (by omega)]; apply mul_lt_mul_of_pos_left _ pv
    have h := mul_pos (mul_pos (sub_pos.mpr lt) pr) rem
    rw [←ex] at h; exact sub_pos.mp (pos_of_mul_pos_left h xpos.le)
  · intro i hi big; have lt : 2<X i := x1 ▸ mono big; have xpos := px i
    have rem : 0<2*X i*(X i+2)-a+2*X i*a*r := by
      nlinarith only [lt,up,sq_nonneg (X i-2),mul_pos (mul_pos xpos pa) pr]
    have ex : (F (X i)-F 2)*(2*X i)=(X i-2)*r*(2*X i*(X i+2)-a+2*X i*a*r) := by
      dsimp only [F]; field_simp; ring
    rw [m1,model i hi]; apply mul_lt_mul_of_pos_left _ pv
    have h := mul_pos (mul_pos (sub_pos.mpr lt) pr) rem
    rw [←ex] at h; exact sub_pos.mp (pos_of_mul_pos_left h (by positivity))
  · rw [←sub_pos,cf,mul_pos_iff_of_pos_left pp,sub_pos]; change scale (2*K)<scale (2*k) ↔ _
    constructor
    · intro h; by_contra! hn; exact h.not_ge (scaleAnti.antitone (by omega))
    · intro h; apply scaleAnti; omega
  · rw [eq_comm,←sub_eq_zero,cf,mul_eq_zero,or_iff_right pp.ne',sub_eq_zero]
    change scale (2*k)=scale (2*K) ↔ _; rw [scaleAnti.injective.eq_iff]; omega
  · rw [←sub_neg,cf,show v*(a*r)*(r-t)<0 ↔ r-t<0 from
      ⟨fun h => lt_of_not_ge fun le => h.not_ge (mul_nonneg pp.le le),mul_neg_of_pos_of_neg pp⟩,
      sub_neg]; change scale (2*k)<scale (2*K) ↔ _
    constructor
    · intro h; by_contra! hn; exact h.not_ge (scaleAnti.antitone (by omega))
    · intro h; apply scaleAnti; omega

end MathlibExt.Probability

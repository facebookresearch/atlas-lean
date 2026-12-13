/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

/-- **Six observations first expose heterogeneous persistence from a lone switch position.**
A stationary two-state chain has distinct or equal stay chances $u,v$ strictly between
zero and one. A positive finite mixture chooses the chain once per word. Retain words
with one switch and record its position, but not which state came first. For each chain
the two switch directions have equal stationary flux; its positive weight below includes
this flux. Up to a common normalization, the symmetric position bins sum the two products
of stay chances on either side. At four or five observations the two distinct bins always
fit one physical chain; at two or three there is only one distinct bin. At six the three
bins fit exactly when all components have the same stay-chance ratio up to reversal. The
middle-bin square gives a strict one-sided certificate otherwise, with no need to identify
individual rates or mixture weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite choices used in
sampling transitions. The mixture separation threshold is local. -/
theorem lone_switch_position_threshold {I : Type*} [Fintype I] [Nonempty I]
    (u v w : I → ℝ) (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) (hv : ∀ i, v i ∈ Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 < w i) :
    let bin := fun a b (i j : ℕ) => a^i*b^j+b^i*a^j
    let B := fun i j => ∑ t,w t*bin (u t) (v t) i j
    let rate := fun t => u t/v t+v t/u t
    let C := B 2 2; let M := B 3 1; let E := B 4 0
    (∀ n∈({2,3}:Finset ℕ),∃ a∈Ioo (0:ℝ) 1,∃ b∈Ioo (0:ℝ) 1,∃ s>0,
      ∀ i j,i+j=n → B i j=s*bin a b i j) ∧
      2*M^2≤C*(E+C) ∧ (2*M^2=C*(E+C) ↔ ∀ i j,rate i=rate j) ∧
      ((∃ a∈Ioo (0:ℝ) 1,∃ b∈Ioo (0:ℝ) 1,∃ s>0,
        ∀ i j,i+j=4 → B i j=s*bin a b i j) ↔ ∀ i j,rate i=rate j) := by
  classical
  intro bin B rate C M E
  have realize (z : ℝ) (hz : 2≤z) : ∃ a∈Ioo (0:ℝ) 1,∃ b∈Ioo (0:ℝ) 1,
      a^2+b^2=z*a*b := by
    let t := (z+√(z^2-4))/2
    have root := Real.sq_sqrt (show 0≤z^2-4 by nlinarith)
    have pt : 0<t := by dsimp [t]; linarith only [hz,Real.sqrt_nonneg (z^2-4)]
    refine ⟨t/(1+t),⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩,
      1/(1+t),⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩,?_⟩
    field_simp; dsimp only [t]; nlinarith only [root]
  have pos i j : 0<B i j := sum_pos (fun t _ => mul_pos (hw t)
    (add_pos (mul_pos (pow_pos (hu t).1 _) (pow_pos (hv t).1 _))
      (mul_pos (pow_pos (hv t).1 _) (pow_pos (hu t).1 _)))) univ_nonempty
  have symm i j : B i j=B j i := by dsimp only [B,bin]; apply sum_congr rfl; intros; ring
  have norm t : (rate t)*(u t*v t)=u t^2+v t^2 := by
    dsimp only [rate]; field_simp [(hu t).1.ne',(hv t).1.ne']
  let W := fun t => w t*(u t*v t)^2
  have wpos t : 0<W t := by
    dsimp only [W]
    exact mul_pos (hw t) (sq_pos_of_pos (mul_pos (hu t).1 (hv t).1))
  have c : C=2*∑ t,W t := by dsimp only [C,B,bin,W]; rw [mul_sum]; apply sum_congr rfl; intros; ring
  have mn : M=∑ t,W t*rate t := by
    dsimp only [M,B,bin,W]; apply sum_congr rfl; intro t _; linear_combination -(w t*u t*v t)*norm t
  have ed : E+C=∑ t,W t*(rate t)^2 := by
    dsimp only [E,C,B,bin,W]; rw [←sum_add_distrib]; apply sum_congr rfl; intro t _
    linear_combination -(w t*(rate t*(u t*v t)+(u t^2+v t^2)))*norm t
  let z := 2*M/C
  have pc : 0<C := pos _ _
  have mean : z*C=2*M := by dsimp only [z]; field_simp
  have mom : 2*(∑ t,W t*(rate t-z)^2)=2*(E+C)-2*z*M := by
    have point t : W t*(rate t-z)^2=W t*(rate t)^2-2*z*(W t*rate t)+z^2*W t := by ring
    simp_rw [point]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mn,←ed]
    linear_combination z*(mean-z*c)
  have gap : C^1*(∑ t,W t*(rate t-z)^2)=C*(E+C)-2*M^2 := by
    rw [pow_one]; linear_combination C/2*mom-M*mean
  have non t : 0≤W t*(rate t-z)^2 := mul_nonneg (wpos t).le (sq_nonneg _)
  have eqv : 2*M^2=C*(E+C) ↔ ∀ i j,rate i=rate j := by
    constructor
    · intro eq
      have zero : (∑ t,W t*(rate t-z)^2)=0 := by
        rw [←eq,sub_self,pow_one] at gap
        exact (mul_eq_zero.mp gap).resolve_left pc.ne'
      have all := (sum_eq_zero_iff_of_nonneg (fun t _ => non t)).mp zero
      have fix t : rate t=z := by
        have h := (mul_eq_zero.mp (all t (mem_univ _))).resolve_left (wpos t).ne'
        nlinarith only [h]
      intro i j; rw [fix i,fix j]
    · intro all; let o : I := Classical.choice inferInstance
      have H : M=(∑ t,W t)*rate o := by
        rw [mn,sum_mul]
        apply sum_congr rfl
        intro t _
        rw [all t o]
      have J : E+C=(∑ t,W t)*(rate o)^2 := by
        rw [ed,sum_mul]
        apply sum_congr rfl
        intro t _
        rw [all t o]
      rw [J,H,c]; ring
  constructor
  · intro n en; simp only [Finset.mem_insert,Finset.mem_singleton] at en
    rcases en with rfl|rfl
    · let Z := 2*B 2 0/B 1 1
      have h : B 1 1≤B 2 0 := sum_le_sum fun t _ => by
        apply mul_le_mul_of_nonneg_left _ (hw t).le
        dsimp only [bin]
        nlinarith only [sq_nonneg (u t-v t)]
      obtain ⟨a,pa,b,pb,e⟩ := realize Z ((le_div_iff₀ (pos 1 1)).mpr (by linarith only [h]))
      let s := B 1 1/bin a b 1 1
      have js : s*bin a b 1 1=B 1 1 :=
        div_mul_cancel₀ _ (by dsimp only [bin]; positivity [pa.1,pb.1])
      have zz : Z*B 1 1=2*B 2 0 := div_mul_cancel₀ _ (pos 1 1).ne'
      refine ⟨a,pa,b,pb,s,div_pos (pos _ _) (by dsimp only [bin]; positivity [pa.1,pb.1]),?_⟩
      have edge : B 2 0=s*bin a b 2 0 := by
        dsimp only [bin] at *
        linear_combination -(Z*js+zz)/2-s*e
      intro i j hij; have hi : i≤2 := by omega
      interval_cases i
      · have hj : j=2 := by omega
        subst j; rw [symm 0 2,edge]; dsimp [bin]; ring
      · have hj : j=1 := by omega
        subst j; exact js.symm
      · have hj : j=0 := by omega
        subst j; exact edge
    · let Z := 1+B 3 0/B 2 1
      have h : B 2 1≤B 3 0 := sum_le_sum fun t _ => by
        apply mul_le_mul_of_nonneg_left _ (hw t).le; dsimp only [bin]
        nlinarith only [mul_nonneg (add_pos (hu t).1 (hv t).1).le (sq_nonneg (u t-v t))]
      have zbound : 1≤B 3 0/B 2 1 := (one_le_div (pos 2 1)).mpr h
      obtain ⟨a,pa,b,pb,e⟩ := realize Z (by dsimp only [Z]; linarith only [zbound])
      let s := B 2 1/bin a b 2 1
      have js : s*bin a b 2 1=B 2 1 :=
        div_mul_cancel₀ _ (by dsimp only [bin]; positivity [pa.1,pb.1])
      have zz : (Z-1)*B 2 1=B 3 0 := by dsimp only [Z]; ring_nf; field_simp [(pos 2 1).ne']
      have edge : B 3 0=s*bin a b 3 0 := by
        dsimp only [bin] at *
        linear_combination -(Z-1)*js-zz-s*(a+b)*e
      refine ⟨a,pa,b,pb,s,div_pos (pos _ _) (by dsimp only [bin]; positivity [pa.1,pb.1]),?_⟩
      intro i j hij; have hi : i≤3 := by omega
      interval_cases i
      · have hj : j=3 := by omega
        subst j; rw [symm 0 3,edge]; dsimp [bin]; ring
      · have hj : j=2 := by omega
        subst j; rw [symm 1 2,←js]; dsimp [bin]; ring
      · have hj : j=1 := by omega
        subst j; exact js.symm
      · have hj : j=0 := by omega
        subst j; exact edge
  · refine ⟨?_,eqv,?_⟩
    · rw [←sub_nonneg,←gap]
      exact mul_nonneg (pow_nonneg pc.le 1) (sum_nonneg fun t _ => non t)
    constructor
    · rintro ⟨a,_,b,_,s,_,fit⟩; apply eqv.mp
      have l := fit 2 2 (by decide); have m := fit 3 1 (by decide); have r := fit 4 0 (by decide)
      dsimp only [C,M,E]; rw [l,m,r]; dsimp only [bin]; ring
    · intro all; let o : I := Classical.choice inferInstance
      let a := u o; let b := v o; let s := C/bin a b 2 2
      have k : rate o*(a*b)=a^2+b^2 := norm o
      have js : s*bin a b 2 2=C := by
        exact div_mul_cancel₀ _ (by dsimp only [bin,a,b]; positivity [(hu o).1,(hv o).1])
      have H : M=(∑ t,W t)*rate o := by
        rw [mn,sum_mul]
        apply sum_congr rfl
        intro t _
        rw [all t o]
      have J : E+C=(∑ t,W t)*(rate o)^2 := by
        rw [ed,sum_mul]
        apply sum_congr rfl
        intro t _
        rw [all t o]
      have mid : M=s*bin a b 3 1 := by
        dsimp only [bin] at js ⊢
        linear_combination H+rate o/2*(-c-js)+s*a*b*k
      have edge : E=s*bin a b 4 0 := by
        dsimp only [bin] at js ⊢
        linear_combination J+(rate o)^2/2*(-c-js)+js+s*(rate o*a*b+a^2+b^2)*k
      have pb : 0<bin a b 2 2 := by dsimp only [bin,a,b]; positivity [(hu o).1,(hv o).1]
      refine ⟨a,hu o,b,hv o,s,div_pos pc pb,?_⟩
      intro i j hij; have hi : i≤4 := by omega
      interval_cases i
      · have hj : j=4 := by omega
        subst j; rw [symm 0 4]; dsimp only [E] at edge; rw [edge]; dsimp [bin]; ring
      · have hj : j=3 := by omega
        subst j; rw [symm 1 3]; dsimp only [M] at mid; rw [mid]; dsimp [bin]; ring
      · have hj : j=2 := by omega
        subst j; exact js.symm
      · have hj : j=1 := by omega
        subst j; exact mid
      · have hj : j=0 := by omega
        subst j; exact edge

end MathlibExt.Probability

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Exact simulation from four tilted cells has incompatible optimal rules across unit odds.**
At unknown odds $s>0$ four cells have masses proportional to $a,bs,cs^2,ds^3$. A rule uses
part of each cell for each output bit and may discard the rest. It must give output odds $s$
at every positive tilt, before learning which tilt will score its acceptance rate. Assume
$a,d>0$ and $0<b-a<c-d<b$. Read a triple $(u,v,w)$ as zero-output coefficients
$(u,v,w,0)$ and one-output coefficients $(0,u,v,w)$. Both $(a,b-a,d)$ and
$(b-c+d,c-d,d)$ are exact. Below unit odds only the first maximizes acceptance; above unit
odds only the second does. Thus there is no uniformly best rule even with randomization
inside each cell. Acceptance comparisons use the unnormalized masses of the retained cells.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, poses a channel with repeated Bernoulli observations.
Proved here: the switch of the best exact randomized extraction rule for four tilted cells.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_cell_odds_simulation_switch (a b c d : ℝ) (ap : 0 < a) (dp : 0 < d)
    (lo : 0 < b - a) (gap : b - a < c - d) (hi : c - d < b) :
    let Y := fun u v w : ℝ => (![0,u,v,w] : Fin 4 → ℝ)
    let N := fun u v w : ℝ => (![u,v,w,0] : Fin 4 → ℝ)
    let K : Fin 4 → ℝ := ![a,b,c,d]
    let R := fun (f : Fin 4 → ℝ) (s : ℝ) => f 0+s*f 1+s^2*f 2+s^3*f 3
    let ok := fun U V => (∀ i,0≤U i ∧ 0≤V i ∧ U i+V i≤K i) ∧ ∀ s>0,R U s=s*R V s
    let L := Y a (b-a) d; let l := N a (b-a) d
    let H := Y (b-c+d) (c-d) d; let h := N (b-c+d) (c-d) d
    ok L l ∧ ok H h ∧ ∀ s>0,∀ U V,ok U V →
      (s<1 → R U s+R V s≤R L s+R l s ∧ (R U s+R V s=R L s+R l s ↔ U=L ∧ V=l)) ∧
      (1<s → R U s+R V s≤R H s+R h s ∧ (R U s+R V s=R H s+R h s ↔ U=H ∧ V=h)) := by
  intro Y N K R ok L l H h
  have fit u v w (un : 0≤u) (vn : 0≤v) (wn : 0≤w) (ua : u≤a) (uv : u+v≤b)
      (vw : v+w≤c) (wd : w≤d) : ok (Y u v w) (N u v w) := by
    constructor
    · intro i; fin_cases i <;> simp [Y,N,K, *]
    · intro s _; dsimp only [Y,N,R]; simp; ring
  have lf : ok L l := fit _ _ _ ap.le lo.le dp.le le_rfl (by ring_nf; rfl) (by linarith) le_rfl
  have hf : ok H h := fit _ _ _ (by linarith) (lo.trans gap).le dp.le (by linarith)
    (by linarith) (by linarith) le_rfl
  refine ⟨lf,hf,?_⟩; intro s sp U V hv
  have poly := hv.2
  have p₁ := poly 1 (by norm_num); have p₂ := poly 2 (by norm_num); have p₃ := poly 3 (by norm_num)
  have p₄ := poly 4 (by norm_num); have p₅ := poly 5 (by norm_num)
  norm_num [R] at p₁ p₂ p₃ p₄ p₅
  have e₀ : U 0=0 := by linarith only [p₁,p₂,p₃,p₄,p₅]
  have e₁ : U 1=V 0 := by linarith only [p₁,p₂,p₃,p₄,p₅]
  have e₂ : U 2=V 1 := by linarith only [p₁,p₂,p₃,p₄,p₅]
  have e₃ : U 3=V 2 := by linarith only [p₁,p₂,p₃,p₄,p₅]
  have e₄ : V 3=0 := by linarith only [p₁,p₂,p₃,p₄,p₅]
  have v₀ := (hv.1 0).2.2; have v₁ := (hv.1 1).2.2; have v₂ := (hv.1 2).2.2
  have v₃ := (hv.1 3).2.2
  rw [e₀,zero_add] at v₀; rw [e₁] at v₁; rw [e₂] at v₂; rw [e₃,e₄,add_zero] at v₃
  change V 0≤a at v₀; change V 0+V 1≤b at v₁; change V 1+V 2≤c at v₂; change V 2≤d at v₃
  have pin u v w (q : V 0=u) (r : V 1=v) (t : V 2=w) : U=Y u v w ∧ V=N u v w := by
    constructor <;> funext i <;> fin_cases i <;> simp [Y,N,e₀,e₁,e₂,e₃,e₄,q,r,t]
  have base := hv.2 s sp; have one : 0<s+1 := by positivity
  constructor
  · intro sl; rw [base,lf.2 s sp]; dsimp only [R,l,N]
    simp only [e₄,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,mul_zero,add_zero]
    have t₀ := mul_nonneg (sub_nonneg.mpr sl.le) (sub_nonneg.mpr v₀)
    have t₁ := mul_nonneg sp.le (sub_nonneg.mpr v₁)
    have t₂ := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr v₃)
    have le : V 0+s*V 1+s^2*V 2≤a+s*(b-a)+s^2*d := by linarith only [t₀,t₁,t₂]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left le one.le]
    · constructor
      · intro eq
        have same : V 0+s*V 1+s^2*V 2=a+s*(b-a)+s^2*d := by
          apply mul_left_cancel₀ one.ne'; linarith only [eq]
        have q := (mul_eq_zero.mp (show (1-s)*(a-V 0)=0 by
          linarith only [same,t₀,t₁,t₂])).resolve_left
          (sub_pos.mpr sl).ne'
        have r := (mul_eq_zero.mp (show s*(b-(V 0+V 1))=0 by
          linarith only [same,t₀,t₁,t₂])).resolve_left sp.ne'
        have t := (mul_eq_zero.mp (show s^2*(d-V 2)=0 by
          linarith only [same,t₀,t₁,t₂])).resolve_left (pow_ne_zero _ sp.ne')
        apply pin <;> linarith only [q,r,t]
      · rintro ⟨rfl,rfl⟩; rfl
  · intro sl; rw [base,hf.2 s sp]; dsimp only [R,h,N]
    simp only [e₄,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,mul_zero,add_zero]
    have k : 0<s^2-s+1 := by nlinarith only [sq_nonneg (s-1)]
    have t₁ := sub_nonneg.mpr v₁; have t₂ := mul_nonneg (sub_nonneg.mpr sl.le) (sub_nonneg.mpr v₂)
    have t₃ := mul_nonneg k.le (sub_nonneg.mpr v₃)
    have le : V 0+s*V 1+s^2*V 2≤b-c+d+s*(c-d)+s^2*d := by linarith only [t₁,t₂,t₃]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left le one.le]
    · constructor
      · intro eq
        have same : V 0+s*V 1+s^2*V 2=b-c+d+s*(c-d)+s^2*d := by
          apply mul_left_cancel₀ one.ne'; linarith only [eq]
        have r : b-(V 0+V 1)=0 := by linarith only [same,t₁,t₂,t₃]
        have q := (mul_eq_zero.mp (show (s-1)*(c-(V 1+V 2))=0 by
          linarith only [same,t₁,t₂,t₃])).resolve_left (sub_pos.mpr sl).ne'
        have t := (mul_eq_zero.mp (show (s^2-s+1)*(d-V 2)=0 by
          linarith only [same,t₁,t₂,t₃])).resolve_left k.ne'
        apply pin <;> linarith only [r,q,t]
      · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory

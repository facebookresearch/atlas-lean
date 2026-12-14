/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Filter Topology

/-- **A majority bit can discard almost all relative decision value at its own error prior.**
Classify a binary state with asymmetric prior but equal mistake costs. In the region
where state one is rare (prior $z\le1/2$), pair each evidence bin with its reflection.
Its smaller and larger conditional masses are $u_i,v_i$ (counts on a common scale are
fine). The full Bayes loss is $F(z)=\sum\min(u_i,z(u_i+v_i))$; if only the favored
side is retained the loss is $G(z)=\min(U,zZ)$, with $U=\sum u_i$ and $Z=\sum(u_i+v_i)$.
Both losses here are on the same count scale. At the prior $e=U/Z$, compression has
its worst *relative* effect: no other rare prior has a smaller full-to-coarse loss
ratio. At equal priors both losses coincide. For a jury of $2n+1$ independent votes
with accuracy $3/4$, the full-to-coarse ratio at that worst prior tends to zero. Thus
a majority bit can be exactly sufficient for the balanced decision and arbitrarily
bad in relative terms for another prior on the very same panel. All vote probabilities
are interior and fixed; the only change in the experiment is its depth.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent votes conditional on the
binary state. The worst-prior relative loss and the vanishing jury risk ratio are proved here. -/
theorem majority_bit_relative_decision_loss :
    let F := fun {I : Type} [Fintype I] (u v : I → ℝ) z => ∑ i,min (u i) (z*(u i+v i))
    (∀ {I : Type} [Fintype I] [Nonempty I] (u v : I → ℝ),(∀ i,0<u i ∧ u i≤v i) →
      let U := ∑ i,u i; let Z := ∑ i,(u i+v i); let e := U/Z
      let G := fun z : ℝ => min U (z*Z)
      e∈Ioc (0:ℝ) (1/2) ∧ ∀ z≥0,F u v e*G z≤F u v z*G e) ∧
      let C := fun n j : ℕ => ((2*n+1).choose (n+1+j):ℝ)
      let u := fun n (j : Fin (n+1)) => C n j*3^(n-j.val)
      let v := fun n (j : Fin (n+1)) => C n j*3^(n+1+j.val)
      let U := fun n => ∑ j,u n j; let Z := fun n => ∑ j,(u n j+v n j)
      Tendsto (fun n => F (u n) (v n) (U n/Z n)/U n) atTop (𝓝 0) := by
  classical
  intro F; constructor
  · intro I inst non u v box U Z e G
    have pu : 0<U := sum_pos (fun i _ => (box i).1) univ_nonempty
    have pz : 0<Z := sum_pos
      (fun i _ => add_pos (box i).1 ((box i).1.trans_le (box i).2)) univ_nonempty
    have balance : e*Z=U := div_mul_cancel₀ _ pz.ne'
    have ge : G e=U := by simp only [G,balance,min_self]
    have halves i : u i≤1/2*(u i+v i) := by linarith [(box i).2]
    have hsum := sum_le_sum (s:=univ) (fun i _ => halves i); rw [←mul_sum] at hsum
    refine ⟨⟨div_pos pu pz,(div_le_iff₀ pz).mpr hsum⟩,?_⟩
    · intro z hz; rw [ge]; by_cases h : z≤e
      · have cap : z*Z≤U := balance ▸ mul_le_mul_of_nonneg_right h pz.le
        rw [show G z=z*Z from min_eq_right cap]; dsimp only [F]; rw [sum_mul,sum_mul]
        apply sum_le_sum; intro i _; rcases le_total (u i) (z*(u i+v i)) with l|r
        · rw [min_eq_left l]
          exact (mul_le_mul_of_nonneg_right (min_le_left ..) (mul_nonneg hz pz.le)).trans
            (mul_le_mul_of_nonneg_left cap (box i).1.le)
        · rw [min_eq_right r]
          have q := mul_le_mul_of_nonneg_right (min_le_right (u i) (e*(u i+v i)))
            (mul_nonneg hz pz.le); nlinarith only [q,congrArg (fun x => z*(u i+v i)*x) balance]
      · have cap := mul_le_mul_of_nonneg_right (le_of_not_ge h) pz.le
        rw [balance] at cap; rw [show G z=U from min_eq_left cap]
        apply mul_le_mul_of_nonneg_right _ pu.le
        apply sum_le_sum; intro i _
        exact min_le_min_left _ (mul_le_mul_of_nonneg_right (le_of_not_ge h)
          (add_nonneg (box i).1.le ((box i).1.trans_le (box i).2).le))
  · intro C u v U Z
    have all (n : ℕ) : Z n=4^(2*n+1) := by
      let f := fun j : ℕ => ((2*n+1).choose j:ℝ)*3^j
      have rev j (hj : j≤n) : u n ⟨j,by omega⟩=f (n-j) := by
        dsimp only [u,C,f]
        rw [←Nat.choose_symm (show n+1+j≤2*n+1 by omega),show 2*n+1-(n+1+j)=n-j by omega]
      have sumA : (∑ i,u n i)=∑ j∈range (n+1),f j := by
        calc _=∑ i : Fin (n+1),f (n-i.val) :=
                sum_congr rfl fun i _ => rev _ (Nat.le_of_lt_succ i.isLt)
             _=∑ j∈range (n+1),f (n-j) := Fin.sum_univ_eq_sum_range (fun j => f (n-j)) _
             _=_ := by simpa using sum_range_reflect f (n+1)
      have sumB : (∑ i,v n i)=∑ j∈range (n+1),f (n+1+j) :=
        Fin.sum_univ_eq_sum_range (fun j => f (n+1+j)) _
      dsimp only [Z]; rw [sum_add_distrib,sumA,sumB,←sum_range_add,show n+1+(n+1)=2*n+1+1 by omega]
      simpa [f,mul_comm,show (3:ℝ)+1=4 by norm_num] using (add_pow (3:ℝ) 1 (2*n+1)).symm
    have central (n : ℕ) : (4:ℝ)^n≤((n:ℝ)+1)*C n 0 := by
      let N := 2*n+1; have q := sum_le_sum (s:=range (N+1)) (fun i _ => Nat.choose_le_middle i N)
      rw [Nat.sum_range_choose,sum_const,card_range,smul_eq_mul] at q
      have h : N/2=n := by dsimp [N]; omega
      have sym : N.choose (n+1)=N.choose n := by
        rw [←Nat.choose_symm (show n≤N by dsimp [N]; omega)]; congr 1; dsimp [N]; omega
      have g : (2:ℕ)^N=2*4^n := by dsimp only [N]; rw [pow_succ,pow_mul]; ring
      rw [h,g,←sym] at q; dsimp only [N] at q; dsimp only [C,Nat.add_zero]
      exact_mod_cast (show 4^n≤(n+1)*((2*n+1).choose (n+1)) by nlinarith only [q])
    have cpos (n : ℕ) (i : Fin (n+1)) : 0<C n i := by
      dsimp only [C]; exact_mod_cast Nat.choose_pos (show n+1+i.val≤2*n+1 by omega)
    have pu n : 0<U n :=
      sum_pos (fun i _ => mul_pos (cpos n i) (pow_pos (by norm_num) _)) univ_nonempty
    have bound n : F (u n) (v n) (U n/Z n)/U n≤6*((n:ℝ)+1)*(Real.sqrt (3/4))^n := by
      let e := U n/Z n; let r := Real.sqrt e; have pz : 0<Z n := by rw [all]; positivity
      have ep : 0<e := div_pos (pu n) pz; have rp : 0<r := Real.sqrt_pos.mpr ep
      have rs : r^2*Z n=U n := by
        rw [show r^2=e from Real.sq_sqrt ep.le]; exact div_mul_cancel₀ _ pz.ne'
      have small i : min (u n i) (e*(u n i+v n i))≤3*r*C n i*3^n := by
        have ci : 0≤C n i := Nat.cast_nonneg _; have xy : u n i≤v n i := by
          dsimp only [u,v]; apply mul_le_mul_of_nonneg_left _ ci
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have id : u n i*v n i=(C n i)^2*3*(3^n)^2 := by
          dsimp only [u,v]; rw [mul_mul_mul_comm,←pow_add,
            show n-i.val+(n+1+i.val)=2*n+1 by omega,pow_succ,mul_comm 2 n,pow_mul]; ring
        by_contra! big; rw [lt_min_iff] at big
        let M := 3*r*C n i*3^n; have nn : 0≤M := by dsimp only [M]; positivity
        have strict := mul_lt_mul_of_pos_left big.2 (nn.trans_lt big.1)
        have grow := mul_le_mul_of_nonneg_right big.1.le nn
        have squ : M^2=e*(9*(C n i)^2*(3^n)^2) := by dsimp only [M]; rw [←Real.sq_sqrt ep.le]; ring
        have aux := mul_nonneg (mul_nonneg ep.le ((by positivity : 0≤u n i))) (sub_nonneg.mpr xy)
        have ident := congrArg (fun y => e*y) id
        nlinarith only [strict,grow,squ,aux,ident,
          mul_nonneg ep.le (mul_nonneg (sq_nonneg (C n i)) (sq_nonneg ((3:ℝ)^n)))]
      have totalC : (∑ i : Fin (n+1),C n i)≤2*(4:ℝ)^n := by
        rw [Fin.sum_univ_eq_sum_range (C n)]; dsimp only [C]
        have a := Nat.sum_range_choose (2*n+1)
        rw [show 2*n+1+1=n+1+(n+1) by omega,sum_range_add] at a
        have le : (∑ i∈range (n+1),(2*n+1).choose (n+1+i))≤2*4^n := by
          rw [pow_succ,pow_mul,show (2:ℕ)^2=4 by decide] at a; omega
        exact_mod_cast le
      have lower : (12:ℝ)^n≤((n:ℝ)+1)*U n := by
        have x : u n 0≤U n :=
          single_le_sum (fun i _ => by dsimp only [u,C]; positivity) (mem_univ _)
        change C n 0*3^n≤U n at x
        calc _=(4:ℝ)^n*3^n := by rw [←mul_pow]; norm_num
             _≤_ := (mul_le_mul_of_nonneg_right (central n) (by positivity : (0:ℝ)≤3^n)).trans
               (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left x (by positivity))
      have upper : U n≤2*(12:ℝ)^n := by
        have term i : u n i≤C n i*3^n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n _)) (cpos n i).le
        have su := sum_le_sum (s:=univ) (fun i _ => term i); rw [←sum_mul] at su
        calc _≤_ := su
             _≤(2*(4:ℝ)^n)*3^n := mul_le_mul_of_nonneg_right totalC (by positivity)
             _=_ := by rw [mul_assoc,←mul_pow]; norm_num
      let K := Real.sqrt (3/4); have sk : K^2=3/4 := Real.sq_sqrt (by norm_num)
      have sq : ((K^n)^2)*(Z n)=4*12^n := by
        rw [←pow_mul,mul_comm n 2,pow_mul,sk,all,pow_succ (4:ℝ),pow_mul]
        rw [mul_comm ((4^2)^n) 4,←mul_assoc,mul_comm _ 4,mul_assoc,←mul_pow]; norm_num
      have rr : r≤K^n := (sq_le_sq₀ rp.le (pow_nonneg (Real.sqrt_nonneg _) _)).mp
        ((mul_le_mul_iff_left₀ pz).mp (by
          rw [rs,sq]; linarith only [upper,pow_nonneg (by norm_num : (0:ℝ)≤12) n]))
      have sf := sum_le_sum (s:=univ) (fun i _ => small i); rw [←sum_mul,←mul_sum] at sf
      apply (div_le_iff₀ (pu n)).mpr
      calc _≤_ := sf
           _≤3*r*(2*4^n)*3^n := by gcongr
           _=6*r*12^n := by rw [show (12:ℝ)=4*3 by norm_num,mul_pow]; ring
           _≤6*(K^n)*(((n:ℝ)+1)*U n) := by gcongr
           _=_ := by ring
    let K := Real.sqrt (3/4); have pk : 0≤K := Real.sqrt_nonneg _
    have uk : K<1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 pk uk
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one pk uk
    have upperlim : Tendsto (fun n : ℕ => 6*((n:ℝ)+1)*K^n) atTop (𝓝 0) := by
      have t := (tendsto_const_nhds (x:=(6:ℝ))).mul (h1.add h2)
      simpa only [pow_one,mul_assoc,add_mul,one_mul,add_zero,mul_zero] using t
    apply squeeze_zero _ bound upperlim
    intro n; apply div_nonneg _ (pu n).le; apply sum_nonneg; intro i _
    have p : 0≤U n/Z n := div_nonneg (pu n).le (by rw [all]; positivity)
    have l : 0≤u n i := mul_nonneg (cpos n i).le (by positivity)
    have r : 0≤v n i := mul_nonneg (cpos n i).le (by positivity)
    exact le_min l (mul_nonneg p (add_nonneg l r))

end MathlibExt.Probability

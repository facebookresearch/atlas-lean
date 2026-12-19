/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Modes of a common marked composition from repeated hypergeometric samples.**
An urn has known size $N$ and an unknown marked count. Each of finitely many independent
batches samples without replacement; restore the urn between batches. The observed
marked and unmarked counts are $s_i,f_i$. Restrict the composition to a nonempty
integer interval on which all observations are feasible, and suppose at least one
ball was observed. Up to factors independent of composition the likelihood is the
product of the corresponding pairs of binomial coefficients. Successive likelihood
ratios decrease strictly. A candidate maximizes the likelihood exactly when its
available neighboring ratios bracket one; any two maximizers are at most one apart.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about several ways to sample Hamming
layers. The likelihood comparison for independent samples from a common finite population
composition is proved here. -/
theorem multi_sample_urn_composition {I : Type*} [Fintype I] (N l h : ℕ) (lh : l ≤ h)
    (hn : h ≤ N) (s f : I → ℕ) (good : ∀ i, s i ≤ l ∧ f i ≤ N - h) (obs : ∃ i, 0 < s i + f i) :
    let L := fun j : ℕ => ∏ i, ((j.choose (s i):ℝ)*(N-j).choose (f i))
    let R := fun j : ℕ => ∏ i, (((j:ℝ)+1)/(j+1-s i)*((N-j-f i)/(N-j:ℝ)))
    let mode := fun j => ∀ t∈Icc l h,L t≤L j
    (∀ j,l≤j → j<h → L (j+1)=R j*L j) ∧
      (∀ x y,l≤x → x<y → y<h → R y<R x) ∧
      (∀ j∈Icc l h,mode j ↔ (l<j → 1≤R (j-1)) ∧ (j<h → R j≤1)) ∧
      (∃ j∈Icc l h,mode j) ∧ ∀ x∈Icc l h,∀ y∈Icc l h,mode x → mode y → x≤y+1 := by
  classical
  intro L R mode
  let A := fun (j : ℕ) (i : I) => ((j:ℝ)+1)/((j:ℝ)+1-s i)
  let B := fun (j : ℕ) (i : I) => ((N:ℝ)-j-f i)/((N:ℝ)-j)
  have lower j (jl : l≤j) i : 0<(j:ℝ)+1-s i := by
    have e : (s i:ℝ)≤j := by exact_mod_cast (good i).1.trans jl
    linarith
  have upper j (jh : j<h) i : 0<(N:ℝ)-j-f i := by
    have z : j+f i<N := by have e := (good i).2; omega
    have u : (j:ℝ)+f i<N := by exact_mod_cast z
    linarith only [u]
  have whole j (jh : j<h) : 0<(N:ℝ)-j := sub_pos.mpr (by exact_mod_cast jh.trans_le hn)
  have ap j (jl : l≤j) i : 0<A j i := div_pos (by positivity) (lower _ jl i)
  have bp j (jh : j<h) i : 0<B j i := div_pos (upper _ jh i) (whole _ jh)
  have pos j (jl : l≤j) (jh : j≤h) : 0<L j := prod_pos (fun i _ => mul_pos
    (Nat.cast_pos.mpr (Nat.choose_pos ((good i).1.trans jl)))
    (Nat.cast_pos.mpr (Nat.choose_pos ((good i).2.trans (Nat.sub_le_sub_left jh N)))))
  have next j (jl : l≤j) (jh : j<h) : L (j+1)=R j*L j := by
    dsimp only [L,R]; rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _
    have sj : s i≤j+1 := (good i).1.trans (by omega)
    have fj : f i≤N-j := (good i).2.trans (Nat.sub_le_sub_left jh.le N)
    have nn : j+1≤N := jh.trans_le hn
    have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq j (s i))
    have v := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq (N-(j+1)) (f i))
    rw [show N-(j+1)+1=N-j by omega] at v
    simp only [Nat.cast_mul,Nat.cast_sub sj,Nat.cast_add,Nat.cast_one] at e
    simp only [Nat.cast_mul,Nat.cast_sub fj,Nat.cast_sub (Nat.le_of_succ_le nn)] at v
    have e' : ((j+1).choose (s i):ℝ)=A j i*(j.choose (s i):ℝ) := by
      dsimp [A]; field_simp [(lower _ jl i).ne']; linarith only [e]
    have v' : ((N-(j+1)).choose (f i):ℝ)=B j i*((N-j).choose (f i):ℝ) := by
      dsimp [B]; field_simp [(whole _ jh).ne']; linarith only [v]
    rw [e',v']; change (A j i*_)*(B j i*_)=((A j i)*(B j i))*(_*_); ring
  have strict x y (xl : l≤x) (xy : x<y) (yh : y<h) : R y<R x := by
    have yl := xl.trans xy.le; have xh := xy.trans yh
    have less : (x:ℝ)<y := by exact_mod_cast xy
    have cmpA i : A y i≤A x i := by
      apply (div_le_div_iff₀ (lower _ yl _) (lower _ xl _)).mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg (s i) : 0≤(s i:ℝ)) (sub_nonneg.mpr less.le)]
    have cmpB i : B y i≤B x i := by
      apply (div_le_div_iff₀ (whole _ yh) (whole _ xh)).mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg (f i) : 0≤(f i:ℝ)) (sub_nonneg.mpr less.le)]
    change (∏ i,A y i*B y i)<∏ i,A x i*B x i
    apply prod_lt_prod₀ (fun i _ => mul_pos (ap _ yl _) (bp _ yh _))
      (fun i _ => mul_le_mul (cmpA i) (cmpB i) (bp _ yh _).le (ap _ xl _).le)
    obtain ⟨i,used⟩ := obs; refine ⟨i,mem_univ _,?_⟩
    by_cases marked : 0<s i
    · have st : A y i<A x i := by
        apply (div_lt_div_iff₀ (lower _ yl _) (lower _ xl _)).mpr
        nlinarith only [mul_pos (Nat.cast_pos.mpr marked : 0<(s i:ℝ)) (sub_pos.mpr less)]
      exact (mul_lt_mul_of_pos_right st (bp _ yh _)).trans_le
        (mul_le_mul_of_nonneg_left (cmpB i) (ap _ xl _).le)
    · have st : B y i<B x i := by
        apply (div_lt_div_iff₀ (whole _ yh) (whole _ xh)).mpr
        have pf : 0<f i := by omega
        nlinarith only [mul_pos (Nat.cast_pos.mpr pf : 0<(f i:ℝ)) (sub_pos.mpr less)]
      exact (mul_lt_mul_of_pos_left st (ap _ yl _)).trans_le
        (mul_le_mul_of_nonneg_right (cmpA i) (bp _ xh _).le)
  have asc j (jl : l≤j) (jh : j<h) : L j≤L (j+1) ↔ 1≤R j := by
    rw [next _ jl jh]; simpa only [one_mul] using
      (show 1*L j≤R j*L j ↔ 1≤R j from mul_le_mul_iff_left₀ (pos _ jl jh.le))
  have desc j (jl : l≤j) (jh : j<h) : L (j+1)≤L j ↔ R j≤1 := by
    rw [next _ jl jh]; simpa only [one_mul] using
      (show R j*L j≤1*L j ↔ R j≤1 from mul_le_mul_iff_left₀ (pos _ jl jh.le))
  have criterion j (hj : j∈Icc l h) : mode j ↔ (l<j → 1≤R (j-1)) ∧ (j<h → R j≤1) := by
    obtain ⟨jl,jh⟩ := Finset.mem_Icc.mp hj; constructor
    · intro best; constructor
      · intro gt; apply (asc _ (by omega) (by omega)).mp; rw [Nat.sub_add_cancel (by omega)]
        exact best _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      · intro lt; exact (desc _ jl lt).mp (best _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
    · rintro ⟨lo,hi⟩ v hv; obtain ⟨vl,vh⟩ := Finset.mem_Icc.mp hv
      rcases le_total v j with vj|jv
      · have chain t (vt : v≤t) (tj : t≤j) : L v≤L t := by
          induction t,vt using Nat.le_induction with
          | base => rfl
          | succ t vt ih =>
            have rt : R (j-1)≤R t := by
              rcases eq_or_lt_of_le (show t≤j-1 by omega) with e|e
              · rw [e]
              · exact (strict t _ (by omega) e (by omega)).le
            have one := (asc t (by omega) (by omega)).mpr ((lo (by omega)).trans rt)
            exact (ih (by omega)).trans one
        exact chain _ vj le_rfl
      · have chain t (jt : j≤t) (th : t≤h) : L t≤L j := by
          induction t,jt using Nat.le_induction with
          | base => rfl
          | succ t jt ih =>
            have rt : R t≤R j := by
              rcases jt.eq_or_lt with e|e
              · rw [e]
              · exact (strict j t jl e (by omega)).le
            have one := (desc t (by omega) (by omega)).mpr (rt.trans (hi (by omega)))
            exact one.trans (ih (by omega))
        exact chain _ jv vh
  refine ⟨next,strict,criterion,exists_max_image (Icc l h) L ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,lh⟩⟩,?_⟩
  intro x hx y hy mx my; by_contra! far
  have xl := (Finset.mem_Icc.mp hx).1; have xh := (Finset.mem_Icc.mp hx).2
  have yl := (Finset.mem_Icc.mp hy).1
  have hi := ((criterion _ hy).mp my).2 (by omega)
  have lo := ((criterion _ hx).mp mx).1 (by omega)
  linarith only [hi,lo,strict y (x-1) yl (by omega) (by omega)]

end MathlibExt.Probability

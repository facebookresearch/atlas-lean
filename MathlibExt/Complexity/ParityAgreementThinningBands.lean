/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

/-- **Parity agreement can split the admissible thinning odds into two disjoint bands.**
An unobserved count ranges from zero through four. Thin its items independently and retain
only trials where the original and surviving counts have the same parity. Given the strictly
positive, normalized survivor histogram $q$ in this cohort, write $u\ge0$ for miss-to-keep
odds and $z=u^2$. A source law fits exactly when $6zq_4\le q_2$, $3zq_3\le q_1$, and
$0\le q_0-zq_2+5z^2q_4$. Its five normalized masses are then unique. The accepted fraction
is unknown and source masses are allowed to vanish. For $q=(7,6,12,1,1)/27$
the exact set of squared odds consists of both closed intervals $[0,1]$ and $[7/5,2]$;
no candidate in the intervening open interval fits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The parity-selected thinning inverse is derived here. -/
theorem parity_agreement_thinning_bands :
    let raw := fun (a : Fin 5 → ℝ) (u : ℝ) =>
      ![a 0+u^2*a 2+u^4*a 4,a 1+3*u^2*a 3,a 2+6*u^2*a 4,a 3,a 4]
    let scaled := fun (p : Fin 5 → ℝ) u (i : Fin 5) => p i/(1+u)^i.val
    let fit := fun (q p : Fin 5 → ℝ) (u : ℝ) => (∀ i,0≤p i) ∧ ∑ i,p i=1 ∧
      ∃ e>0,∀ i,raw (scaled p u) u i=e*q i
    let a := fun (q : Fin 5 → ℝ) u => ![q 0-u^2*q 2+5*u^4*q 4,q 1-3*u^2*q 3,
      q 2-6*u^2*q 4,q 3,q 4]
    let law := fun q (u : ℝ) (i : Fin 5) => a q u i*(1+u)^i.val/(∑ j,a q u j*(1+u)^j.val)
    (∀ (q : Fin 5 → ℝ),(∀ i,0<q i) → (∑ i,q i)=1 → ∀ u≥0,
      ((∃ p,fit q p u) ↔ 6*u^2*q 4≤q 2 ∧ 3*u^2*q 3≤q 1 ∧ 0≤q 0-u^2*q 2+5*u^4*q 4) ∧
        (∀ p,fit q p u → p=law q u)) ∧
      (∀ u≥0, (∃ p,fit (![7/27,6/27,12/27,1/27,1/27] : Fin 5 → ℝ) p u) ↔
        u^2∈Icc (0:ℝ) 1 ∪ Icc (7/5:ℝ) 2) := by
  classical
  intro raw scaled fit a law
  have inv (c q : Fin 5 → ℝ) (u e : ℝ) : (∀ i,raw c u i=e*q i) ↔ ∀ i,c i=e*a q u i := by
    constructor
    · intro hits; have h0 := hits 0; have h1 := hits 1; have h2 := hits 2
      have h3 := hits 3; have h4 := hits 4; dsimp only [raw] at h0 h1 h2 h3 h4
      change c 0+u^2*c 2+u^4*c 4=e*q 0 at h0
      change c 1+3*u^2*c 3=e*q 1 at h1
      change c 2+6*u^2*c 4=e*q 2 at h2
      change c 3=e*q 3 at h3; change c 4=e*q 4 at h4
      intro i; fin_cases i
      · change c 0=e*(q 0-u^2*q 2+5*u^4*q 4); linear_combination h0-u^2*h2+5*u^4*h4
      · change c 1=e*(q 1-3*u^2*q 3); linear_combination h1-3*u^2*h3
      · change c 2=e*(q 2-6*u^2*q 4); linear_combination h2-6*u^2*h4
      · exact h3
      · exact h4
    · intro h i; fin_cases i <;> simp [raw,h,a] <;> ring
  have main (q : Fin 5 → ℝ) (pq : ∀ i,0<q i) (u : ℝ) (hu : 0≤u) :
      ((∃ p,fit q p u) ↔ 6*u^2*q 4≤q 2 ∧ 3*u^2*q 3≤q 1 ∧ 0≤q 0-u^2*q 2+5*u^4*q 4) ∧
        ∀ p,fit q p u → p=law q u := by
    let b := fun i : Fin 5 => a q u i*(1+u)^i.val; let Z := ∑ i,b i
    have one : 0<1+u := by linarith only [hu]
    have info p (h : fit q p u) : ∃ e>0,(∀ i,p i=e*b i) ∧ e*Z=1 ∧ ∀ i,0≤a q u i := by
      obtain ⟨pp,tot,e,pe,hit⟩ := h; have z := (inv _ _ _ _).mp hit
      have val i : p i=e*b i := by
        have he := (div_eq_iff (pow_pos one i.val).ne').mp (z i)
        dsimp only [b]; linear_combination he
      refine ⟨e,pe,val,?_,?_⟩
      · dsimp only [Z]; rw [mul_sum]; simpa only [←val] using tot
      · intro i; have l := (z i).symm; exact nonneg_of_mul_nonneg_right
          (l ▸ div_nonneg (pp i) (pow_pos one i.val).le) pe
    constructor
    · constructor
      · rintro ⟨p,f⟩; obtain ⟨_,_,_,_,nn⟩ := info _ f
        have l := nn 2; have m := nn 1; have c := nn 0
        change 0≤q 2-6*u^2*q 4 at l; change 0≤q 1-3*u^2*q 3 at m
        exact ⟨by linarith only [l],by linarith only [m],c⟩
      · rintro ⟨l,m,c⟩; have nn (i : Fin 5) : 0≤a q u i := by
          fin_cases i
          · exact c
          · exact sub_nonneg.mpr m
          · exact sub_nonneg.mpr l
          · exact (pq 3).le
          · exact (pq 4).le
        have zz : 0<Z := by
          apply sum_pos' (fun i _ => mul_nonneg (nn i) (pow_pos one _).le)
          exact ⟨4,mem_univ _,mul_pos (by exact pq 4) (pow_pos one _)⟩
        refine ⟨fun i => b i/Z,fun i => div_nonneg (mul_nonneg (nn i) (pow_pos one _).le) zz.le,
          by rw [←sum_div]; exact div_self zz.ne',1/Z,one_div_pos.mpr zz,?_⟩
        apply (inv _ _ _ _).mpr; intro i; dsimp only [scaled,b]
        field_simp [zz.ne',(pow_pos one i.val).ne']
    · intro p f; obtain ⟨e,pe,vals,v,_⟩ := info _ f
      have zz : Z≠0 := by intro bad; rw [bad,mul_zero] at v; norm_num at v
      funext i; change p i=b i/Z; apply (eq_div_iff zz).mpr; rw [vals]; linear_combination b i*v
  refine ⟨fun q pq _ u hu => main q pq u hu,?_⟩
  intro u hu; rw [(main _ (by intro i; fin_cases i <;> norm_num) u hu).1]
  change (6*u^2*(1/27)≤12/27 ∧ 3*u^2*(1/27)≤6/27 ∧
    0≤7/27-u^2*(12/27)+5*u^4*(1/27)) ↔ (0≤u^2 ∧ u^2≤1) ∨ (7/5≤u^2 ∧ u^2≤2)
  have fact : (7:ℝ)/27-u^2*(12/27)+5*u^4*(1/27)=(1/27)*(u^2-1)*(5*u^2-7) := by ring
  rw [fact]; constructor
  · rintro ⟨l,_,b⟩; rcases le_or_gt (u^2) 1 with z|strict
    · exact Or.inl ⟨sq_nonneg _,z⟩
    by_cases q : 7/5≤u^2
    · exact Or.inr ⟨q,by linarith only [l]⟩
    · nlinarith only [b,mul_neg_of_pos_of_neg (show 0<(1/27:ℝ)*(u^2-1) by nlinarith only [strict])
        (show 5*u^2-7<0 by linarith only [lt_of_not_ge q])]
  · rintro (⟨_,l⟩|⟨l,z⟩)
    · refine ⟨by linarith only [l],by linarith only [l],?_⟩
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith only [l]) (by linarith only [l])
    · exact ⟨by linarith only [z],by linarith only [z],
        mul_nonneg (by nlinarith only [l]) (by linarith only [l])⟩

end MathlibExt.Probability

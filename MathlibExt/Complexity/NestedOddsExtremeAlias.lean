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

/-- **Adjacent threshold correlations and one extreme pair leave a reciprocal odds ambiguity.**
At cuts $0,\dots,n$ let the cumulative probabilities be strictly between zero and one.
For nested cut indicators the squared correlation is the square of their covariance
divided by the product of their variances. Record these correlations between adjacent
cuts and the probability that a first draw is in the lowest bin and a second independent
draw in the highest. Any competing cumulative odds profile agrees everywhere or equals
the original odds divided by the product of its two endpoint odds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.13 and Fact 1.14, p. 27, express cube variance and
specialize it to binary outcomes. The ambiguity from nested correlations and an extreme pair
probability is proved here. -/
theorem nested_odds_extreme_alias (n : ℕ) (p q : ℕ → ℝ) (pp : ∀ i ≤ n, p i ∈ Set.Ioo (0 : ℝ) 1)
    (pq : ∀ i ≤ n, q i ∈ Set.Ioo (0 : ℝ) 1) :
    let O := fun (p : ℕ → ℝ) i => p i/(1-p i)
    let V := fun x : ℝ => x*(1-x)
    let R := fun (p : ℕ → ℝ) i => (p i*(1-p (i+1)))^2/(V (p i)*V (p (i+1)))
    let B := fun (p : ℕ → ℝ) => p 0*(1-p n)
    ((∀ i < n,R p i=R q i) ∧ B p=B q ↔ (∀ i≤n,p i=q i) ∨
      ∀ i≤n,O q i=O p i/(O p 0*O p n)) := by
  intro O V R B
  have pos x (a : ∀ i≤n,x i∈Set.Ioo (0:ℝ) 1) i (h : i≤n) : 0<O x i :=
    div_pos (a i h).1 (sub_pos.mpr (a i h).2)
  have pair x (px : ∀ i≤n,x i∈Set.Ioo (0:ℝ) 1) i (hi : i < n) : R x i=O x i/O x (i+1) := by
    have a := px i hi.le; have b := px (i+1) (by omega)
    dsimp only [R,V,O]; field_simp [a.1.ne',b.1.ne',(sub_pos.mpr a.2).ne',(sub_pos.mpr b.2).ne']
  have inv x (px : ∀ i≤n,x i∈Set.Ioo (0:ℝ) 1) i (h : i≤n) : x i=O x i/(1+O x i) := by
    have d := sub_pos.mpr (px i h).2; have s := pos x px i h
    apply (eq_div_iff (by linarith only [s] : 1+O x i≠0)).mpr; dsimp only [O]; field_simp; ring
  have ext x (px : ∀ i≤n,x i∈Set.Ioo (0:ℝ) 1) : B x=O x 0/((1+O x 0)*(1+O x n)) := by
    have a := pos x px 0 (by omega); have b := pos x px n le_rfl
    dsimp only [B]; rw [inv x px 0 (by omega),inv x px n le_rfl]
    field_simp [show 1+O x 0≠0 by linarith only [a],
      show 1+O x n≠0 by linarith only [b]]; ring
  have a := pos p pp 0 (by omega); have b := pos p pp n le_rfl
  have curve (u : ℝ) (pu : 0<u) (scale : ∀ i≤n,O q i=u*O p i) :
      B p=B q ↔ u=1 ∨ u*O p 0*O p n=1 := by
    rw [ext p pp,ext q pq,scale 0 (by omega),scale n le_rfl]
    have non (t : ℝ) (ht : 0<t) : 1+t≠0 := by linarith only [ht]
    rw [div_eq_div_iff (mul_ne_zero (non _ a) (non _ b))
      (mul_ne_zero (non _ (mul_pos pu a)) (non _ (mul_pos pu b))),←sub_eq_zero]
    have factor : O p 0*((1+u*O p 0)*(1+u*O p n))-u*O p 0*((1+O p 0)*(1+O p n))=
        O p 0*(u-1)*(u*O p 0*O p n-1) := by ring
    rw [factor,mul_eq_zero,mul_eq_zero,or_iff_right a.ne',sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨obs,cell⟩; let u := O q 0/O p 0; have pu : 0<u := div_pos (pos q pq 0 (by omega)) a
    have scale i (hi : i≤n) : O q i=u*O p i := by
      induction i with
      | zero => exact (div_mul_cancel₀ _ a.ne').symm
      | succ i ih =>
        have h := obs i (by omega); rw [pair p pp i (by omega),pair q pq i (by omega)] at h
        have eq := (div_eq_div_iff (pos p pp (i+1) hi).ne' (pos q pq (i+1) hi).ne').mp h
        rw [ih (by omega)] at eq; apply mul_left_cancel₀ (pos p pp i (by omega)).ne'
        linear_combination eq
    rcases (curve u pu scale).mp cell with v|v
    · left; intro i hi; rw [inv p pp i hi,inv q pq i hi,scale i hi,v,one_mul]
    · right; intro i hi; rw [scale i hi]; apply (eq_div_iff (mul_pos a b).ne').mpr
      linear_combination O p i*v
  · rintro (eq|eq)
    · refine ⟨fun i hi => ?_,?_⟩
      · dsimp only [R,V]; rw [eq i hi.le,eq (i+1) (by omega)]
      · dsimp only [B]; rw [eq 0 (by omega),eq n le_rfl]
    · let u := 1/(O p 0*O p n); have pu : 0<u := one_div_pos.mpr (mul_pos a b)
      have scale i (hi : i≤n) : O q i=u*O p i := by rw [eq i hi]; dsimp only [u]; ring
      refine ⟨fun i hi => ?_,(curve u pu scale).mpr (Or.inr ?_)⟩
      · rw [pair p pp _ hi,pair q pq _ hi,scale i hi.le,scale (i+1) (by omega)]; field_simp [pu.ne']
      · dsimp only [u]; field_simp [a.ne',b.ne']

end MathlibExt.Probability

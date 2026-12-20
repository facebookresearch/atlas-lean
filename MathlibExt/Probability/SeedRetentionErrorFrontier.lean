/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Selective retention of public extractor seeds

Probabilistic reading of `joint`: when each `p s` and `u` are probability laws, `w s` is the
mass of accepted runs with seed `s` and `b = ∑ s, w s`, conditioning on acceptance leaves the
output law at each seed unchanged, and `joint` gives the statistical distance between the
retained seed paired with its output and the retained seed paired with an independent
reference output. The retained seed need not remain uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3(7), p. 169; §6.2.1, Definition 6.16, p. 178. Vadhan defines strong extraction
when every seed is disclosed. This exact conditional retention frontier is pointwise for one
source, not a single filter promised to work for all sources.
-/

@[expose] public section
namespace MathlibExt.Probability.SeedRetentionErrorFrontier
open Finset
variable {S Y : Type*} [Fintype S] [Nonempty S] [Fintype Y]

/-- **Error for a disclosed seed.** Take half the sum of absolute pointwise differences
between that seed's conditional output law and a reference law. Uniform reference gives the
usual error from fairness. No optimization over the source is performed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3(7), p. 169, for the half-norm formula for statistical distance; §6.2.1,
Definition 6.16, p. 178, for the strong-extractor setting. This score is conditional on one
seed. -/
noncomputable def localError (p : S → Y → ℝ) (u : Y → ℝ) (s : S) := (∑ y, |p s y-u y|)/2

omit [Nonempty S] in
/-- **Error after seed-only retention.** For real tables `p` and `u`, nonnegative weights
$w_s$ and any $b>0$, half the $\ell^1$ distance between the tables $(w_s/b)\,p_s(y)$ and
$(w_s/b)\,u(y)$ equals $\bigl(\sum_s w_s\,\mathrm{localError}(p,u,s)\bigr)/b$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3(7), p. 169; §6.2.1, Definition 6.16, p. 178. Definition 6.16 exposes the
whole original seed. The conditional calculation after a seed-only release decision is derived
here. -/
theorem joint (p : S → Y → ℝ) (u : Y → ℝ) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (b : ℝ) (hb : 0 < b) :
    (∑ s, ∑ y, |w s/b*p s y - w s/b*u y|)/2 = (∑ s,w s*localError p u s)/b := by
  simp_rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg (hw _) hb.le),← mul_sum]; unfold localError
  rw [sum_div, sum_div]; apply sum_congr rfl; intro s _; ring

/-- **Fill the least-error seeds first.** On a finite nonempty seed set with nonnegative
prior mass $q_s$, errors $e_s$ and a retention budget $b$ with $0<b\le\sum_s q_s$, there are
a threshold $t$ and a fraction $0\le\alpha\le1$ such that the profile $w$ accepting all of
$q_s$ when $e_s<t$, the mass $\alpha q_s$ when $e_s=t$ and nothing when $e_s>t$ satisfies
$0\le w_s\le q_s$ and $\sum_s w_s=b$. Every $z$ with $0\le z_s\le q_s$ and $\sum_s z_s=b$
has $\sum_s w_s e_s\le\sum_s z_s e_s$, with equality exactly when $z_s=q_s$ whenever
$e_s<t$ and $z_s=0$ whenever $e_s>t$.

Sources: E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Theorem 1.14 (the bathtub principle),
for the optimality of $w$: take $f=e$, $G=b$ and $g=z/q$ on the finite measure space with
point masses $q_s$. Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16, p. 178, for the public-seed error setting. The equality
characterization is proved here. -/
theorem frontier (q e : S → ℝ) (hq : ∀ s, 0 ≤ q s) (b : ℝ) (hb : 0 < b) (cap : b ≤ ∑ s, q s) :
    ∃ t α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      let w := fun s ↦ if e s<t then q s else if e s=t then α*q s else 0
      (∀ s, 0 ≤ w s ∧ w s ≤ q s) ∧ (∑ s,w s) = b ∧
      ∀ z : S → ℝ, (∀ s, 0 ≤ z s ∧ z s ≤ q s) → (∑ s,z s)=b →
        (∑ s,w s*e s) ≤ ∑ s,z s*e s ∧ ((∑ s,w s*e s) = ∑ s,z s*e s ↔
          ∀ s, (e s<t → z s=q s) ∧ (t<e s → z s=0)) := by
  classical
  let below := fun t ↦ ∑ s with e s<t,q s
  let through := fun t ↦ ∑ s with e s≤t,q s
  let candidates := univ.filter (fun s ↦ b ≤ through (e s))
  obtain ⟨j,_,hi⟩ := univ.exists_max_image e univ_nonempty
  have full : through (e j) = ∑ s, q s := by dsimp [through]; rw [filter_true_of_mem hi]
  have ne : candidates.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,full ▸ cap⟩⟩
  obtain ⟨k,hk,minim⟩ := candidates.exists_min_image e ne; let t := e k
  have cover : b ≤ through t := (mem_filter.mp hk).2
  have lo : below t < b := by
    let A := univ.filter (fun s ↦ e s<t); by_cases h : A.Nonempty
    · obtain ⟨i,mem,top⟩ := A.exists_max_image e h
      have eq : A = univ.filter (fun s ↦ e s≤e i) := by
        ext x; simp only [mem_filter,mem_univ,true_and]; constructor
        · intro m; exact top x m
        · intro m; exact mem_filter.mpr ⟨mem_univ _,m.trans_lt (mem_filter.mp mem).2⟩
      have yes : below t = through (e i) := congrArg (fun T : Finset S ↦ ∑ j ∈ T,q j) eq
      by_contra! no; have ic : i ∈ candidates := mem_filter.mpr ⟨mem_univ _,yes ▸ no⟩
      exact (not_lt_of_ge (minim i ic)) (mem_filter.mp mem).2
    · change (∑ i ∈ A,q i) < b; simpa [not_nonempty_iff_eq_empty.mp h] using hb
  let B := univ.filter (fun s ↦ e s=t); let mass := ∑ s ∈ B,q s
  have sum : below t + mass = through t := by
    have union : univ.filter (fun s ↦ e s<t) ∪ B = univ.filter (fun s ↦ e s≤t) := by
      ext x; simp [B]; grind
    have dis : Disjoint (univ.filter (fun s ↦ e s<t)) B := disjoint_left.mpr (by
      intro i hi he; simp [B] at hi he; linarith)
    dsimp only [below,mass,through]; rw [← sum_union dis,union]
  have mp : 0 < mass := by linarith
  let α := (b-below t)/mass
  refine ⟨t,α,div_nonneg (by linarith) mp.le,(div_le_one₀ mp).mpr (by linarith),?_⟩
  intro w
  have sw : ∑ s,w s = b := by
    dsimp only [w]; rw [sum_ite]; have e' :
        (∑ i ∈ univ.filter (fun s ↦ ¬e s<t), if e i=t then α*q i else 0) = α*mass := by
      rw [← sum_filter, mul_sum]; apply sum_congr _ (fun _ _ ↦ rfl); ext x; simp [B]; grind
    rw [e']; change below t + (b-below t)/mass*mass = b; rw [div_mul_cancel₀ _ mp.ne']; ring
  have αlo : 0 ≤ α := div_nonneg (by linarith) mp.le
  have αhi : α ≤ 1 := (div_le_one₀ mp).mpr (by linarith)
  refine ⟨?_,sw,?_⟩
  · intro s; dsimp only [w]; split_ifs <;> simp [hq, mul_nonneg αlo (hq s),
      mul_le_of_le_one_left (hq s) αhi]
  intro z hz sz
  let gap := fun s ↦ (z s-w s)*(e s-t)
  have nn s : 0 ≤ gap s := by
    dsimp [gap,w]; split_ifs with l m
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hz s).2) (sub_nonpos.mpr l.le)
    · simp [m]
    · exact mul_nonneg (by simpa using (hz s).1) (sub_nonneg.mpr (le_of_not_gt l))
  have eq : (∑ s,z s*e s)-(∑ s,w s*e s) = ∑ s,gap s := by
    dsimp [gap]; simp_rw [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,sz,sw]; ring
  have ge : (∑ s,w s*e s) ≤ ∑ s,z s*e s := sub_nonneg.mp (eq ▸ sum_nonneg fun s _ ↦ nn s)
  refine ⟨ge,?_⟩; constructor
  · intro same s
    have all := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ nn s)).mp (show ∑ s,gap s = 0 by linarith)
    have v := all s (mem_univ s); dsimp [gap,w] at v
    constructor <;> intro h <;> split_ifs at v <;> grind
  · intro setting; have zero : ∑ s,gap s = 0 := by
      apply sum_eq_zero; intro s _; have v := setting s; dsimp [gap,w]; split_ifs <;> grind
    linarith

end MathlibExt.Probability.SeedRetentionErrorFrontier

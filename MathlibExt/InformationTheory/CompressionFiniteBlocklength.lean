/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin

namespace InformationTheory

open Finset Real
open scoped ENNReal

/-- **Finite-blocklength source compression bounds.** For a finite source, consider the
least error of a $k$-bit code with ordinary errors and the least error when every wrong
reconstruction must instead be signaled as a failure. For every $\tau>0$ the former is
at least $\Pr[-\log_2 p(X)> k+\tau]-2^{-\tau}$, the latter is no smaller, and the latter
is at most $\Pr[-\log_2 p(X)\ge k]$. The mass thresholds keep their strict and non-strict
inequalities, including atoms tied at $2^{-k}$. The positive-slack assumption follows the
source; the comparison also holds without it.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, §11.1, Theorem 11.4, pp. 214–215, finite-alphabet case.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem compression_finite_blocklength {A : Type*} [Fintype A] [DecidableEq A]
    (p : PMF A) (k : ℕ) {τ : ℝ} (_hτ : 0 < τ) :
    let N := 2^k
    let err := fun (f : A → Fin N) (g : Fin N → Option A) =>
      ∑ x, if g (f x) = some x then 0 else p x
    let ordinary := ⨅ f, ⨅ g, err f g
    let flagged := ⨅ f, ⨅ g, ⨅ (_ : ∀ x, g (f x) = some x ∨ g (f x) = none), err f g
    let slack := ENNReal.ofReal ((2 : ℝ) ^ (-τ))
    (∑ x, if p x < slack / N then p x else 0) ≤ ordinary + slack ∧
    ordinary ≤ flagged ∧ flagged ≤ ∑ x, if p x ≤ (N : ℝ≥0∞)⁻¹ then p x else 0 := by
  classical
  let N := 2^k
  let s := ENNReal.ofReal ((2 : ℝ)^(-τ))
  have hn : 0 < N := by dsimp [N]; positivity
  have hn0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  let err := fun (f : A → Fin N) (g : Fin N → Option A) =>
    ∑ x, if g (f x) = some x then 0 else p x
  let F := fun (f : A → Fin N) (g : Fin N → Option A) => ∀ x, g (f x) = some x ∨ g (f x) = none
  change _ ≤ (⨅ f, ⨅ g, err f g) + s ∧ (⨅ f, ⨅ g, err f g) ≤ (⨅ f, ⨅ g, ⨅ (_ : F f g), err f g) ∧ _
  have hsum : ∑ x, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  constructor
  · simp_rw [ENNReal.iInf_add]
    refine le_iInf fun f => le_iInf fun g => ?_
    let T := univ.filter fun x => g (f x) = some x ∧ p x < s / N
    have hc : T.card ≤ N := by
      rw [← Fintype.card_fin N]
      exact (card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) (fun x hx y hy he =>
        Option.some.inj ((mem_filter.mp hx).2.1.symm.trans
          ((congrArg g he).trans (mem_filter.mp hy).2.1)))).trans_eq card_univ
    have ht : ∑ x ∈ T, p x ≤ s := calc
      _ ≤ ∑ _x ∈ T, s / N := sum_le_sum fun _ hx => (mem_filter.mp hx).2.2.le
      _ = T.card * (s/N) := by simp [nsmul_eq_mul]
      _ ≤ N * (s/N) := by gcongr
      _ = _ := by rw [mul_comm, ENNReal.div_mul_cancel hn0 (ENNReal.natCast_ne_top _)]
    refine le_trans ?_ (add_le_add le_rfl ht)
    change (∑ x, if p x < s / N then p x else 0) ≤ err f g + ∑ x ∈ T, p x
    dsimp only [err,T]; rw [sum_filter, ← sum_add_distrib]
    apply sum_le_sum; intro x _; split_ifs <;> simp_all
  constructor
  · exact le_iInf fun f => le_iInf fun g => le_iInf fun _ => iInf_le_of_le f (iInf_le _ g)
  · let S := univ.filter fun x => (N : ℝ≥0∞)⁻¹ < p x
    have hsmall : S.card < N := by
      rcases S.eq_empty_or_nonempty with he | hne
      · simpa [he] using hn
      · have hlt (x) (hx : x ∈ S) : (N : ℝ)⁻¹ < (p x).toReal := by
          have h := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hn0) (p.apply_ne_top x)).mpr
            (mem_filter.mp hx).2
          simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast] using h
        have ht := sum_lt_sum_of_nonempty hne hlt
        have hu : ∑ x, (p x).toReal = 1 := by
          rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), hsum, ENNReal.toReal_one]
        have hb : ∑ x ∈ S, (p x).toReal ≤ 1 := (sum_le_sum_of_subset_of_nonneg
          (subset_univ _) (fun _ _ _ => ENNReal.toReal_nonneg)).trans_eq hu
        have hh := ht.trans_le hb
        rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_lt_iff₀ (by exact_mod_cast hn),
          one_mul] at hh
        exact_mod_cast hh
    let e : S ↪ Fin (N-1) := Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_coe, Fintype.card_fin] using (show S.card ≤ N-1 by omega)))
    let last : Fin N := ⟨N-1, by omega⟩
    let en (x : A) : Fin N := if h : x ∈ S then ⟨(e ⟨x,h⟩).val, by omega⟩ else last
    let de (j : Fin N) : Option A :=
      if h : ∃ x : S, (e x).val = j.val then some h.choose.val else none
    have hgood (x : A) (hx : x ∈ S) : de (en x) = some x := by
      let z : S := ⟨x,hx⟩
      have he : (en x).val = (e z).val := by simp [en,hx,z]
      have h : ∃ x' : S, (e x').val = (en x).val := ⟨z,he.symm⟩
      simp only [de, dite_eq_left h]
      exact congrArg (fun z : S => some z.val) (e.injective (Fin.ext (h.choose_spec.trans he)))
    have hbad (x : A) (hx : x ∉ S) : de (en x) = none := by
      have no : ¬ ∃ z : S, (e z).val = last.val := by
        rintro ⟨z,hz⟩; exact (e z).isLt.ne hz
      simp only [en, dite_eq_right hx, de, dite_eq_right no]
    refine iInf_le_of_le en (iInf_le_of_le de (iInf_le_of_le (fun x =>
      if hx : x ∈ S then Or.inl (hgood x hx) else Or.inr (hbad x hx)) ?_))
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [hgood x hx]
    · have hp := le_of_not_gt (show ¬ (N:ℝ≥0∞)⁻¹ < p x from
        fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩))
      change (if de (en x) = some x then 0 else p x) ≤ if p x ≤ (N:ℝ≥0∞)⁻¹ then p x else 0
      simp [hbad x hx,hp]

end InformationTheory

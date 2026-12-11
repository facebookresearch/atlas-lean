/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset


/-!
# Strong Blackwell dominance in type spaces

The state and two type spaces are finite and nonempty. The joint law is nonnegative
and has total mass one. The strictly positive prior is the source's standing
assumption, but the equivalence holds without a prescribed or strictly positive prior.
Extensions have a finite nonempty third component and preserve each original joint atom. Action
sets are arbitrary nonempty sets of real utility vectors, including unbounded sets and
sets without an attained optimum.

`MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.optimalDecisionValue`
is the extended-real supremum of policy payoffs.
`MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.IsExtension`
specifies finite nonnegative extensions preserving every joint atom.
`MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.StrongBlackwellDominates`
compares policy values for every such extension and every nonempty action set.

## Main results

* The theorem
`MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.strongBlackwellDominance_typeSpace_iff` ([source](https://doi.org/10.1257/aer.20230430))
  characterizes dominance by subsingleton positive state or second-type support at each first type.

The private proof lemmas are:

* `MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.row_policy`
  chooses a policy action dominating a finite row under either support condition.
* `MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.dominance_of_support`
  combines these choices and compares the extended-real suprema over policies.
* `MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.binary_value`
  computes the value for the two actions consisting of zero and one utility vector.
* `MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.support_of_no_cross`
  obtains the support alternatives when positive atoms at distinct states share a second type.
* `MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.no_cross_atoms`
  proves that restriction from dominance using equal masses at two positive atoms;
  the third component reveals the state on the residual mass.
* `MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.dominance_iff_support`
  proves the characterization for any nonnegative joint law of total mass one,
  without assumptions on its state marginal.

## References

* B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals",
  *American Economic Review* 114(9) (2024), 2981–3006,
  Section V, p. 2996; https://doi.org/10.1257/aer.20230430.
-/

@[expose] public section

namespace MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted

noncomputable def optimalDecisionValue {Ω E : Type*} [Fintype Ω] [Fintype E]
    (w : Ω → E → ℝ) (actions : Set (Ω → ℝ)) : EReal :=
  ⨆ d : E → actions, ((∑ e, ∑ ω, w ω e * (d e).val ω : ℝ) : EReal)

def IsExtension {Ω T₁ T₂ T₃ : Type*} [Fintype Ω] [Fintype T₁]
    [Fintype T₂] [Fintype T₃] (Q : Ω → T₁ → T₂ → ℝ)
    (Q' : Ω → T₁ → T₂ → T₃ → ℝ) : Prop :=
  (∀ ω t₁ t₂ t₃, 0 ≤ Q' ω t₁ t₂ t₃) ∧
    (∑ ω, ∑ t₁, ∑ t₂, ∑ t₃, Q' ω t₁ t₂ t₃) = 1 ∧
    ∀ ω t₁ t₂, (∑ t₃, Q' ω t₁ t₂ t₃) = Q ω t₁ t₂

def StrongBlackwellDominates {Ω T₁ T₂ : Type*} [Fintype Ω] [Fintype T₁]
    [Fintype T₂] (Q : Ω → T₁ → T₂ → ℝ) : Prop :=
  ∀ (T₃ : Type) (_ : Fintype T₃) (_ : Nonempty T₃)
    (Q' : Ω → T₁ → T₂ → T₃ → ℝ), IsExtension Q Q' →
    ∀ actions : Set (Ω → ℝ), actions.Nonempty →
      optimalDecisionValue (fun ω (e : T₂ × T₃) => ∑ t₁, Q' ω t₁ e.1 e.2) actions ≤
        optimalDecisionValue (fun ω (e : T₁ × T₃) => ∑ t₂, Q' ω e.1 t₂ e.2) actions

private theorem row_policy (Ω T : Type*) [Fintype Ω] [Nonempty Ω]
    [Fintype T] [Nonempty T] (w : Ω → T → ℝ) (hw : ∀ ω t, 0 ≤ w ω t)
    (hs : {ω | 0 < ∑ t, w ω t}.Subsingleton ∨
      {t | 0 < ∑ ω, w ω t}.Subsingleton) (d : T → Ω → ℝ) :
    ∃ t, (∑ ω, ∑ s, w ω s * d s ω) ≤ ∑ ω, ∑ s, w ω s * d t ω := by
  classical
  rcases hs with hs | hs
  · obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, ∀ ω, 0 < ∑ t, w ω t → ω = ω₀ := by
      rcases hs.eq_empty_or_singleton with h | ⟨ω₀, h⟩
      · exact ⟨Classical.arbitrary Ω, fun ω hω => by
          have : ω ∈ (∅ : Set Ω) := h ▸ hω
          exact this.elim⟩
      · exact ⟨ω₀, fun ω hω => Set.mem_singleton_iff.mp (h ▸ hω)⟩
    obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ (fun t => d t ω₀)
      Finset.univ_nonempty
    refine ⟨t, Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun s _ => ?_⟩
    by_cases hω : ω = ω₀
    · subst ω
      exact mul_le_mul_of_nonneg_left (ht s (Finset.mem_univ _)) (hw _ _)
    · have hsum : (∑ t, w ω t) = 0 := le_antisymm
        (le_of_not_gt fun h => hω (hω₀ ω h)) (Finset.sum_nonneg fun t _ => hw _ _)
      have hz : w ω s = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ => hw ω t)).mp hsum s (Finset.mem_univ _)
      simp [hz]
  · obtain ⟨t₀, ht₀⟩ : ∃ t₀, ∀ t, 0 < ∑ ω, w ω t → t = t₀ := by
      rcases hs.eq_empty_or_singleton with h | ⟨t₀, h⟩
      · exact ⟨Classical.arbitrary T, fun t ht => by
          have : t ∈ (∅ : Set T) := h ▸ ht
          exact this.elim⟩
      · exact ⟨t₀, fun t ht => Set.mem_singleton_iff.mp (h ▸ ht)⟩
    refine ⟨t₀, Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun s _ => ?_⟩
    by_cases hs : s = t₀
    · subst s
      exact le_rfl
    · have hsum : (∑ ω, w ω s) = 0 := le_antisymm
        (le_of_not_gt fun h => hs (ht₀ s h)) (Finset.sum_nonneg fun ω _ => hw _ _)
      have hz : w ω s = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun ω _ => hw ω s)).mp hsum ω (Finset.mem_univ _)
      simp [hz]

private theorem dominance_of_support (Ω T₁ T₂ : Type*) [Fintype Ω] [Nonempty Ω]
    [Fintype T₁] [Fintype T₂] [Nonempty T₂] (Q : Ω → T₁ → T₂ → ℝ)
    (hs : ∀ t₁, {ω | 0 < ∑ t₂, Q ω t₁ t₂}.Subsingleton ∨
      {t₂ | 0 < ∑ ω, Q ω t₁ t₂}.Subsingleton) : StrongBlackwellDominates Q := by
  classical
  intro T₃ _ _ Q' hQ' actions _
  have hle (ω) (t₁) (t₂) (t₃) : Q' ω t₁ t₂ t₃ ≤ Q ω t₁ t₂ := by
    rw [← hQ'.2.2 ω t₁ t₂]
    exact Finset.single_le_sum (fun t _ => hQ'.1 ω t₁ t₂ t) (Finset.mem_univ _)
  refine iSup_le fun d => ?_
  have hex (t₁) (t₃) : ∃ t₂,
      (∑ ω, ∑ s, Q' ω t₁ s t₃ * (d (s, t₃)).val ω) ≤
        ∑ ω, ∑ s, Q' ω t₁ s t₃ * (d (t₂, t₃)).val ω := by
    apply row_policy Ω T₂ (fun ω s => Q' ω t₁ s t₃) (fun ω s => hQ'.1 ω t₁ s t₃)
    rcases hs t₁ with h | h
    · exact Or.inl (h.anti fun ω hω => lt_of_lt_of_le hω
        (Finset.sum_le_sum fun s _ => hle ω t₁ s t₃))
    · exact Or.inr (h.anti fun s hs => lt_of_lt_of_le hs
        (Finset.sum_le_sum fun ω _ => hle ω t₁ s t₃))
  choose pick hpick using hex
  let d₁ : T₁ × T₃ → actions := fun e => d (pick e.1 e.2, e.2)
  apply le_trans _ (le_iSup (fun d₁ : T₁ × T₃ → actions =>
    ((∑ e, ∑ ω, (∑ t₂, Q' ω e.1 t₂ e.2) * (d₁ e).val ω : ℝ) : EReal)) d₁)
  apply EReal.coe_le_coe_iff.mpr
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  calc
    (∑ t₂, ∑ t₃, ∑ ω, ∑ t₁, Q' ω t₁ t₂ t₃ * (d (t₂, t₃)).val ω) =
        ∑ t₁, ∑ t₃, ∑ ω, ∑ t₂, Q' ω t₁ t₂ t₃ * (d (t₂, t₃)).val ω := by
      trans ∑ t₂, ∑ t₃, ∑ t₁, ∑ ω, Q' ω t₁ t₂ t₃ * (d (t₂, t₃)).val ω
      · apply Finset.sum_congr rfl
        intro t₂ _
        apply Finset.sum_congr rfl
        intro t₃ _
        rw [Finset.sum_comm]
      trans ∑ t₂, ∑ t₁, ∑ t₃, ∑ ω, Q' ω t₁ t₂ t₃ * (d (t₂, t₃)).val ω
      · apply Finset.sum_congr rfl
        intro t₂ _
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₃ _
      rw [Finset.sum_comm]
    _ ≤ ∑ t₁, ∑ t₃, ∑ ω, ∑ t₂, Q' ω t₁ t₂ t₃ * (d₁ (t₁, t₃)).val ω :=
      Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₃ _ => hpick t₁ t₃

private theorem binary_value (Ω E : Type*) [Fintype Ω] [Fintype E]
    (w : Ω → E → ℝ) (u : Ω → ℝ) :
    optimalDecisionValue w {0, u} =
      ((∑ e, max (∑ ω, w ω e * u ω) 0 : ℝ) : EReal) := by
  classical
  let d : E → ({0, u} : Set (Ω → ℝ)) := fun e =>
    if 0 ≤ ∑ ω, w ω e * u ω then ⟨u, by simp⟩ else ⟨0, by simp⟩
  have hd : (∑ e, ∑ ω, w ω e * (d e).val ω) =
      ∑ e, max (∑ ω, w ω e * u ω) 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : 0 ≤ ∑ ω, w ω e * u ω
    · simp [d, h]
    · simp [d, h, max_eq_right (le_of_not_ge h)]
  apply le_antisymm
  · refine iSup_le fun f => EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun e _ => ?_)
    rcases Set.mem_insert_iff.mp (f e).property with h | h
    · rw [h]
      simp
    · rw [Set.mem_singleton_iff.mp h]
      exact le_max_left _ _
  · rw [← hd]
    exact le_iSup (fun f : E → ({0, u} : Set (Ω → ℝ)) =>
      ((∑ e, ∑ ω, w ω e * (f e).val ω : ℝ) : EReal)) d

private theorem support_of_no_cross (Ω T₁ T₂ : Type*) [Fintype Ω] [Fintype T₂]
    (Q : Ω → T₁ → T₂ → ℝ) (hQ : ∀ ω t₁ t₂, 0 ≤ Q ω t₁ t₂)
    (hc : ∀ t₁ ω v s t, 0 < Q ω t₁ s → 0 < Q v t₁ t → ω ≠ v → s = t) :
    ∀ t₁, {ω | 0 < ∑ t₂, Q ω t₁ t₂}.Subsingleton ∨
      {t₂ | 0 < ∑ ω, Q ω t₁ t₂}.Subsingleton := by
  classical
  intro t₁
  by_cases hs : {ω | 0 < ∑ t₂, Q ω t₁ t₂}.Subsingleton
  · exact Or.inl hs
  obtain ⟨ω, hω, v, hv, hne⟩ := Set.not_subsingleton_iff.mp hs
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun t _ => hQ ω t₁ t)).mp hω
  obtain ⟨t, _, hvt⟩ := (Finset.sum_pos_iff_of_nonneg (fun t _ => hQ v t₁ t)).mp hv
  have hst : s = t := hc t₁ ω v s t hs hvt hne
  subst t
  apply Or.inr
  apply Set.subsingleton_of_forall_eq s
  intro t ht
  obtain ⟨u, _, hu⟩ := (Finset.sum_pos_iff_of_nonneg (fun u _ => hQ u t₁ t)).mp ht
  by_cases h : u = ω
  · subst u
    exact (hc t₁ v ω s t hvt hu hne.symm).symm
  · exact (hc t₁ ω u s t hs hu (Ne.symm h)).symm

private theorem no_cross_atoms (Ω T₁ T₂ : Type*) [Fintype Ω]
    [Fintype T₁] [Fintype T₂] (Q : Ω → T₁ → T₂ → ℝ)
    (hQ : ∀ ω t₁ t₂, 0 ≤ Q ω t₁ t₂)
    (htotal : (∑ ω, ∑ t₁, ∑ t₂, Q ω t₁ t₂) = 1)
    (hdom : StrongBlackwellDominates Q)
    (x : T₁) (a b : Ω) (c d : T₂)
    (ha : 0 < Q a x c) (hb : 0 < Q b x d) (hab : a ≠ b) : c = d := by
  classical
  by_contra hcd
  let δ := min (Q a x c) (Q b x d)
  have hδ : 0 < δ := lt_min ha hb
  let f : Ω → T₁ → T₂ → ℝ := fun ω t₁ t₂ =>
    (if ω = a then if t₁ = x then if t₂ = c then δ else 0 else 0 else 0) +
      (if ω = b then if t₁ = x then if t₂ = d then δ else 0 else 0 else 0)
  have hf (ω) (t₁) (t₂) : 0 ≤ f ω t₁ t₂ := by
    dsimp [f]
    split_ifs <;> linarith
  have hfQ (ω) (t₁) (t₂) : f ω t₁ t₂ ≤ Q ω t₁ t₂ := by
    by_cases hω : ω = a
    · subst ω
      by_cases h₁ : t₁ = x
      · subst t₁
        by_cases h₂ : t₂ = c
        · subst t₂
          simp [f, hab, δ]
        · simpa [f, hab, h₂] using hQ a x t₂
      · simpa [f, hab, h₁] using hQ a t₁ t₂
    · by_cases h₁ : ω = b
      · subst ω
        by_cases h₂ : t₁ = x
        · subst t₁
          by_cases h₃ : t₂ = d
          · subst t₂
            simp [f, hω, δ]
          · simpa [f, hω, h₃] using hQ b x t₂
        · simpa [f, hω, h₂] using hQ b t₁ t₂
      · simpa [f, hω, h₁] using hQ ω t₁ t₂
  let e := Fintype.equivFin Ω
  let Q' : Ω → T₁ → T₂ → Option (Fin (Fintype.card Ω)) → ℝ := fun ω t₁ t₂ z =>
    match z with
    | none => f ω t₁ t₂
    | some r => if e ω = r then Q ω t₁ t₂ - f ω t₁ t₂ else 0
  have hQ' (ω) (t₁) (t₂) (z) : 0 ≤ Q' ω t₁ t₂ z := by
    cases z with
    | none => exact hf ω t₁ t₂
    | some r =>
      dsimp [Q']
      split
      · exact sub_nonneg.mpr (hfQ ω t₁ t₂)
      · exact le_rfl
  have hmarg (ω) (t₁) (t₂) : (∑ z, Q' ω t₁ t₂ z) = Q ω t₁ t₂ := by
    simp [Q', Fintype.sum_option]
  have hext : IsExtension Q Q' := ⟨hQ', by simpa only [hmarg] using htotal, hmarg⟩
  let u : Ω → ℝ := fun ω => if ω = a then 1 else if ω = b then -1 else 0
  have hn₁ (t₁) : (∑ ω, (∑ t₂, Q' ω t₁ t₂ none) * u ω) = 0 := by
    simp only [Q', f, Finset.sum_add_distrib, Finset.sum_ite_irrel, add_mul, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : t₁ = x <;> simp [u, Ne.symm hab, h]
  have hn₂ (t₂) : (∑ ω, (∑ t₁, Q' ω t₁ t₂ none) * u ω) =
      (if t₂ = c then δ else 0) - (if t₂ = d then δ else 0) := by
    simp only [Q', f, Finset.sum_add_distrib, Finset.sum_ite_irrel, add_mul, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : t₂ = d <;> simp [u, Ne.symm hab, sub_eq_add_neg, h]
  have hn₂sum : (∑ t₂, max (∑ ω, (∑ t₁, Q' ω t₁ t₂ none) * u ω) 0) = δ := by
    simp only [hn₂]
    have hterm (t₂) : max ((if t₂ = c then δ else 0) - (if t₂ = d then δ else 0)) 0 =
        if t₂ = c then δ else 0 := by
      by_cases hc : t₂ = c
      · subst t₂
        simp [hcd, hδ.le]
      · by_cases hd : t₂ = d
        · simp [hd, Ne.symm hcd, neg_nonpos.mpr hδ.le]
        · simp [hc, hd]
    simp only [hterm]
    simp
  have hs₁ (t₁) (r) : (∑ ω, (∑ t₂, Q' ω t₁ t₂ (some r)) * u ω) =
      (∑ t₂, (Q (e.symm r) t₁ t₂ - f (e.symm r) t₁ t₂)) * u (e.symm r) := by
    have hi (ω) : e ω = r ↔ ω = e.symm r := (e.eq_symm_apply).symm
    simp [Q', hi, Finset.sum_ite_irrel, ite_mul]
  have hs₂ (t₂) (r) : (∑ ω, (∑ t₁, Q' ω t₁ t₂ (some r)) * u ω) =
      (∑ t₁, (Q (e.symm r) t₁ t₂ - f (e.symm r) t₁ t₂)) * u (e.symm r) := by
    have hi (ω) : e ω = r ↔ ω = e.symm r := (e.eq_symm_apply).symm
    simp [Q', hi, Finset.sum_ite_irrel, ite_mul]
  have hsums (r) :
      (∑ t₂, max (∑ ω, (∑ t₁, Q' ω t₁ t₂ (some r)) * u ω) 0) =
        ∑ t₁, max (∑ ω, (∑ t₂, Q' ω t₁ t₂ (some r)) * u ω) 0 := by
    simp only [hs₁, hs₂]
    have hm₁ (t₁) : max ((∑ t₂, (Q (e.symm r) t₁ t₂ - f (e.symm r) t₁ t₂)) *
        u (e.symm r)) 0 =
        (∑ t₂, (Q (e.symm r) t₁ t₂ - f (e.symm r) t₁ t₂)) * max (u (e.symm r)) 0 := by
      rw [mul_max_of_nonneg _ _ (Finset.sum_nonneg fun t₂ _ =>
        sub_nonneg.mpr (hfQ _ _ _)), mul_zero]
    have hm₂ (t₂) : max ((∑ t₁, (Q (e.symm r) t₁ t₂ - f (e.symm r) t₁ t₂)) *
        u (e.symm r)) 0 =
        (∑ t₁, (Q (e.symm r) t₁ t₂ - f (e.symm r) t₁ t₂)) * max (u (e.symm r)) 0 := by
      rw [mul_max_of_nonneg _ _ (Finset.sum_nonneg fun t₁ _ =>
        sub_nonneg.mpr (hfQ _ _ _)), mul_zero]
    simp only [hm₁, hm₂]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hcompare := hdom (Option (Fin (Fintype.card Ω))) inferInstance inferInstance
    Q' hext {0, u} (by simp)
  rw [binary_value, binary_value] at hcompare
  have hcompare' := EReal.coe_le_coe_iff.mp hcompare
  simp only [Fintype.sum_prod_type] at hcompare'
  rw [Finset.sum_comm, Finset.sum_comm (f := fun t₁ z =>
    max (∑ ω, (∑ t₂, Q' ω t₁ t₂ z) * u ω) 0)] at hcompare'
  simp only [Fintype.sum_option, hn₂sum, hsums, hn₁, max_self, Finset.sum_const_zero,
    zero_add] at hcompare'
  linarith

/-- `MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted.dominance_iff_support`
characterizes strong Blackwell dominance on finite nonempty state and type spaces
for any nonnegative joint law of total mass one, without assumptions on its prior. -/
private theorem dominance_iff_support
    (Ω T₁ T₂ : Type*) [Fintype Ω] [Nonempty Ω]
    [Fintype T₁] [Nonempty T₁] [Fintype T₂] [Nonempty T₂]
    (Q : Ω → T₁ → T₂ → ℝ)
    (hQ_nonneg : ∀ ω t₁ t₂, 0 ≤ Q ω t₁ t₂)
    (hQ_total : (∑ ω, ∑ t₁, ∑ t₂, Q ω t₁ t₂) = 1) :
    StrongBlackwellDominates Q ↔
      ∀ t₁ : T₁,
        {ω : Ω | 0 < ∑ t₂, Q ω t₁ t₂}.Subsingleton ∨
          {t₂ : T₂ | 0 < ∑ ω, Q ω t₁ t₂}.Subsingleton := by
  constructor
  · intro hdom
    exact support_of_no_cross Ω T₁ T₂ Q hQ_nonneg
      (no_cross_atoms Ω T₁ T₂ Q hQ_nonneg hQ_total hdom)
  · exact dominance_of_support Ω T₁ T₂ Q

/-- **Strong Blackwell dominance in type spaces** (Brooks–Frankel–Kamenica,
*Comparisons of signals*, American Economic Review 114(9) (2024), 2981–3006,
Section V, p. 2996, the analog of Theorem 1;
https://doi.org/10.1257/aer.20230430).
For finite nonempty state and type spaces, let `Q` be a nonnegative joint law of total
mass one with strictly positive state marginal `μ₀`. Component one strongly Blackwell
dominates component two if and only if, for each `t₁`, either the positive support of
`Q(ω,t₁) = ∑ t₂, Q ω t₁ t₂` contains at most one state or the positive support of
`Q(t₁,t₂) = ∑ ω, Q ω t₁ t₂` contains at most one second-component type.
Extensions are arbitrary finite joint laws preserving every original joint atom.
A decision problem is any nonempty set of real utility vectors on the states; its
optimal value is the supremum in the extended reals of expected utility over all
policies depending only on the observed components. This convention includes
unbounded action sets and problems whose maximum is not attained. Finite extensions
have arbitrary cardinality and need not be independent of the original components.
The hypotheses `hQ_prior` and `hμ₀_interior` are kept from the source; the proof does
not use them. -/
public theorem strongBlackwellDominance_typeSpace_iff
    (Ω T₁ T₂ : Type*) [Fintype Ω] [Nonempty Ω]
    [Fintype T₁] [Nonempty T₁] [Fintype T₂] [Nonempty T₂]
    (μ₀ : Ω → ℝ) (Q : Ω → T₁ → T₂ → ℝ)
    (hQ_nonneg : ∀ ω t₁ t₂, 0 ≤ Q ω t₁ t₂)
    (hQ_total : (∑ ω, ∑ t₁, ∑ t₂, Q ω t₁ t₂) = 1)
    (hQ_prior : ∀ ω, (∑ t₁, ∑ t₂, Q ω t₁ t₂) = μ₀ ω)
    (hμ₀_interior : ∀ ω, 0 < μ₀ ω) :
    StrongBlackwellDominates Q ↔
      ∀ t₁ : T₁,
        {ω : Ω | 0 < ∑ t₂, Q ω t₁ t₂}.Subsingleton ∨
          {t₂ : T₂ | 0 < ∑ ω, Q ω t₁ t₂}.Subsingleton
    := by
  exact dominance_iff_support Ω T₁ T₂ Q hQ_nonneg hQ_total

end MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted

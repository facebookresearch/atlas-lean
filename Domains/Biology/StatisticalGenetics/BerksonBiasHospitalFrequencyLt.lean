/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Ring

/-!
# Berkson's inequality: hospital admission induces negative association

Among admitted persons, two diseases that are independent in the population become negatively
associated. For incidences `p_i ∈ (0, 1)`, non-trigger probabilities `t_i ∈ [0, 1]`,
`t₀ ∈ (0, 1]`, and distinct diseases `a` and `b` with `t_a < 1` and `t_b < 1`, disease `a` is
strictly less frequent among admitted persons with disease `b` than among admitted persons
without it.

Both groups are specified by the diagnoses other than `a` (since `a ≠ b`), so the pair formula
`hospitalFrequency_eq_sum_erase` rewrites each frequency as a fraction of sums over diagnoses
without `a`. Reindexing the sums for the group with `b` by inserting `b` (`sum_over_mem`) and
factoring out `p_b` and `1 - p_b` puts both fractions over the same index set `restSets` with
population weights `restWeight`. Each numerator and denominator is then a linear function of
`∑ W` and `∑ W X` (`num_mem_eq`, `den_mem_eq`, `num_nomem_eq`, `den_nomem_eq`), and the
difference of the cross products is the negated positive product
`p_a (1 - p_a) (1 - t_a) (1 - t_b) (∑ W) (∑ W X)`, giving the strict inequality.

## Main statements

* `hospitalFrequency_lt`: **Berkson's inequality** (Berkson 1946).

## References

Sources: J. Berkson, "Limitations of the application of fourfold table analysis to hospital
data", Biometrics Bull. 2 (1946) 47–53; reprinted Int. J. Epidemiol. 43 (2014) 511–515.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyLt

open Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
  (diseaseSetProb hospitalMass hospitalFrequency hospitalFrequency_eq_sum_erase)
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def restWeight (p : ι → ℝ) (a b : ι) (T : Finset ι) : ℝ :=
  (∏ i ∈ T, p i) * ∏ i ∈ (Tᶜ.erase a).erase b, (1 - p i)

private def restSets (a b : ι) : Finset (Finset ι) :=
  univ.filter (fun T => b ∉ T ∧ a ∉ T)

private def numWith' (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ S ∈ univ.filter (fun S => b ∈ S ∧ a ∉ S),
    p a * ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase a, (1 - p i)) * (1 - t a * (t₀ * ∏ i ∈ S, t i))

private def denWith' (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ S ∈ univ.filter (fun S => b ∈ S ∧ a ∉ S),
    (p a * ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase a, (1 - p i)) * (1 - t a * (t₀ * ∏ i ∈ S, t i))
      + (1 - p a) * ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase a, (1 - p i)) * (1 - (t₀ * ∏ i ∈ S, t i)))

private def numWithout' (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ S ∈ restSets a b,
    p a * ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase a, (1 - p i)) * (1 - t a * (t₀ * ∏ i ∈ S, t i))

private def denWithout' (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ S ∈ restSets a b,
    (p a * ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase a, (1 - p i)) * (1 - t a * (t₀ * ∏ i ∈ S, t i))
      + (1 - p a) * ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase a, (1 - p i)) * (1 - (t₀ * ∏ i ∈ S, t i)))

private def numWith (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ T ∈ restSets a b, p a * restWeight p a b T * (1 - t a * t b * (t₀ * ∏ i ∈ T, t i))

private def denWith (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ T ∈ restSets a b, (p a * restWeight p a b T * (1 - t a * t b * (t₀ * ∏ i ∈ T, t i))
    + (1 - p a) * restWeight p a b T * (1 - t b * (t₀ * ∏ i ∈ T, t i)))

private def numWithout (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ T ∈ restSets a b, p a * restWeight p a b T * (1 - t a * (t₀ * ∏ i ∈ T, t i))

private def denWithout (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ T ∈ restSets a b, (p a * restWeight p a b T * (1 - t a * (t₀ * ∏ i ∈ T, t i))
    + (1 - p a) * restWeight p a b T * (1 - (t₀ * ∏ i ∈ T, t i)))

private def sumW (p : ι → ℝ) (a b : ι) : ℝ :=
  ∑ T ∈ restSets a b, restWeight p a b T

private def sumWX (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) : ℝ :=
  ∑ T ∈ restSets a b, restWeight p a b T * (t₀ * ∏ i ∈ T, t i)

private theorem mem_restSets {a b : ι} {T : Finset ι} :
    T ∈ restSets a b ↔ b ∉ T ∧ a ∉ T := by
  unfold restSets
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

private theorem empty_mem_restSets (a b : ι) : ∅ ∈ restSets a b := by
  rw [mem_restSets]
  exact ⟨notMem_empty b, notMem_empty a⟩

omit [Fintype ι] in
private theorem erase_mem_iff (a b : ι) (hab : a ≠ b) (S : Finset ι) :
    (b ∈ S.erase a) ↔ (b ∈ S) := by
  rw [mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨hab.symm, h⟩⟩

omit [Fintype ι] in
private theorem erase_notMem_iff (a b : ι) (hab : a ≠ b) (S : Finset ι) :
    (b ∉ S.erase a) ↔ (b ∉ S) := by
  rw [mem_erase]
  exact ⟨fun h hS => h ⟨hab.symm, hS⟩, fun hS h => hS h.2⟩

private theorem freq_congr_mem (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) (hab : a ≠ b) :
    hospitalFrequency p t₀ t (fun S => b ∈ S) a
      = hospitalFrequency p t₀ t (fun S => (fun T => b ∈ T) (S.erase a)) a := by
  unfold hospitalFrequency
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr (erase_mem_iff a b hab S).symm Iff.rfl
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact (erase_mem_iff a b hab S).symm

private theorem freq_congr_nomem (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) (hab : a ≠ b) :
    hospitalFrequency p t₀ t (fun S => b ∉ S) a
      = hospitalFrequency p t₀ t (fun S => (fun T => b ∉ T) (S.erase a)) a := by
  unfold hospitalFrequency
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr (erase_notMem_iff a b hab S).symm Iff.rfl
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact (erase_notMem_iff a b hab S).symm

private theorem sum_over_mem (a b : ι) (hab : a ≠ b) (F : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S => b ∈ S ∧ a ∉ S), F S =
      ∑ T ∈ restSets a b, F (insert b T) := by
  symm
  refine sum_nbij' (insert b) (·.erase b) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT
    have haT := (mem_restSets.mp hT).2
    refine mem_filter.mpr ⟨mem_univ _, mem_insert_self b T, ?_⟩
    simp only [mem_insert]
    exact not_or.mpr ⟨hab, haT⟩
  · intro S hS
    have haS := (mem_filter.mp hS).2.2
    exact mem_restSets.mpr ⟨notMem_erase b S, fun h => haS (mem_erase.mp h).2⟩
  · intro T hT
    exact erase_insert (mem_restSets.mp hT).1
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2.1

private theorem restWeight_insert (p : ι → ℝ) (a b : ι) (T : Finset ι) (hbT : b ∉ T) :
    (∏ i ∈ insert b T, p i) * ∏ i ∈ (insert b T)ᶜ.erase a, (1 - p i)
      = p b * restWeight p a b T := by
  rw [prod_insert hbT, compl_insert, ← erase_right_comm]
  unfold restWeight
  ring

omit [Fintype ι] in
private theorem nonAdmit_insert (t₀ : ℝ) (t : ι → ℝ) (T : Finset ι) (b : ι) (hbT : b ∉ T) :
    t₀ * ∏ i ∈ insert b T, t i = t b * (t₀ * ∏ i ∈ T, t i) := by
  rw [prod_insert hbT]
  ring

private theorem restWeight_mem (p : ι → ℝ) (a b : ι) (T : Finset ι) (hab : a ≠ b)
    (hbT : b ∉ T) :
    (∏ i ∈ T, p i) * ∏ i ∈ Tᶜ.erase a, (1 - p i) = (1 - p b) * restWeight p a b T := by
  have hbmem : b ∈ Tᶜ.erase a := mem_erase.mpr ⟨hab.symm, mem_compl.mpr hbT⟩
  have hprod := prod_erase_mul (Tᶜ.erase a) (fun i => 1 - p i) hbmem
  rw [← hprod]
  unfold restWeight
  ring

private theorem restWeight_pos (p : ι → ℝ) (a b : ι) (T : Finset ι)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) : 0 < restWeight p a b T := by
  unfold restWeight
  exact mul_pos (prod_pos (fun i _ => hp0 i)) (prod_pos (fun i _ => sub_pos.mpr (hp1 i)))

omit [Fintype ι] [DecidableEq ι] in
private theorem nonAdmit_nonneg (t₀ : ℝ) (t : ι → ℝ) (T : Finset ι)
    (ht0 : ∀ i, 0 ≤ t i) (ht₀ : 0 < t₀) : 0 ≤ t₀ * ∏ i ∈ T, t i :=
  mul_nonneg ht₀.le (prod_nonneg (fun i _ => ht0 i))

omit [Fintype ι] [DecidableEq ι] in
private theorem nonAdmit_le_one (t₀ : ℝ) (t : ι → ℝ) (T : Finset ι)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (ht₀' : t₀ ≤ 1) :
    t₀ * ∏ i ∈ T, t i ≤ 1 := by
  calc t₀ * ∏ i ∈ T, t i ≤ 1 * ∏ i ∈ T, t i :=
        mul_le_mul_of_nonneg_right ht₀' (prod_nonneg (fun i _ => ht0 i))
    _ = ∏ i ∈ T, t i := one_mul _
    _ ≤ 1 := prod_le_one₀ (fun i _ => ht0 i) (fun i _ => ht1 i)

omit [Fintype ι] [DecidableEq ι] in
private theorem nonAdmit_empty (t₀ : ℝ) (t : ι → ℝ) : t₀ * ∏ i ∈ (∅ : Finset ι), t i = t₀ := by
  rw [prod_empty, mul_one]

private theorem num_reindex (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) (hab : a ≠ b) :
    numWith' p t t₀ a b = p b * numWith p t t₀ a b := by
  unfold numWith' numWith
  rw [sum_over_mem a b hab, mul_sum]
  refine sum_congr rfl (fun T hT => ?_)
  have hbT := (mem_restSets.mp hT).1
  rw [restWeight_insert p a b T hbT, nonAdmit_insert t₀ t T b hbT]
  ring

private theorem den_reindex (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) (hab : a ≠ b) :
    denWith' p t t₀ a b = p b * denWith p t t₀ a b := by
  unfold denWith' denWith
  rw [sum_over_mem a b hab, mul_sum]
  refine sum_congr rfl (fun T hT => ?_)
  have hbT := (mem_restSets.mp hT).1
  rw [restWeight_insert p a b T hbT, nonAdmit_insert t₀ t T b hbT]
  ring

private theorem num_noreindex (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) (hab : a ≠ b) :
    numWithout' p t t₀ a b = (1 - p b) * numWithout p t t₀ a b := by
  unfold numWithout' numWithout
  rw [mul_sum]
  refine sum_congr rfl (fun T hT => ?_)
  have hbT := (mem_restSets.mp hT).1
  rw [restWeight_mem p a b T hab hbT]
  ring

private theorem den_noreindex (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) (hab : a ≠ b) :
    denWithout' p t t₀ a b = (1 - p b) * denWithout p t t₀ a b := by
  unfold denWithout' denWithout
  rw [mul_sum]
  refine sum_congr rfl (fun T hT => ?_)
  have hbT := (mem_restSets.mp hT).1
  rw [restWeight_mem p a b T hab hbT]
  ring

private theorem num_mem_eq (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) :
    numWith p t t₀ a b
      = p a * sumW p a b - p a * t a * t b * sumWX p t t₀ a b := by
  unfold numWith sumW sumWX
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun T _ => ?_)
  ring

private theorem den_mem_eq (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) :
    denWith p t t₀ a b
      = sumW p a b - (1 - p a + p a * t a) * t b * sumWX p t t₀ a b := by
  unfold denWith sumW sumWX
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun T _ => ?_)
  ring

private theorem num_nomem_eq (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) :
    numWithout p t t₀ a b = p a * sumW p a b - p a * t a * sumWX p t t₀ a b := by
  unfold numWithout sumW sumWX
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun T _ => ?_)
  ring

private theorem den_nomem_eq (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) :
    denWithout p t t₀ a b = sumW p a b - (1 - p a + p a * t a) * sumWX p t t₀ a b := by
  unfold denWithout sumW sumWX
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun T _ => ?_)
  ring

private theorem den_mem_pos (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) (T : Finset ι)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1)
    (hb : t b < 1) :
    0 < p a * restWeight p a b T * (1 - t a * t b * (t₀ * ∏ i ∈ T, t i))
      + (1 - p a) * restWeight p a b T * (1 - t b * (t₀ * ∏ i ∈ T, t i)) := by
  have hW := restWeight_pos p a b T hp0 hp1
  have hX0 := nonAdmit_nonneg t₀ t T ht0 ht₀
  have hX1 := nonAdmit_le_one t₀ t T ht0 ht1 ht₀'
  have htbX : t b * (t₀ * ∏ i ∈ T, t i) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hX1 (ht0 b)) (by rwa [mul_one])
  have h1 : 0 < 1 - t a * t b * (t₀ * ∏ i ∈ T, t i) := by
    rw [mul_assoc]
    exact sub_pos.mpr
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (ht1 a) (mul_nonneg (ht0 b) hX0))
        (by rwa [one_mul]))
  have h2 : 0 < 1 - t b * (t₀ * ∏ i ∈ T, t i) := sub_pos.mpr htbX
  exact add_pos (mul_pos (mul_pos (hp0 a) hW) h1)
    (mul_pos (mul_pos (sub_pos.mpr (hp1 a)) hW) h2)

private theorem den_nomem_pos (p t : ι → ℝ) (t₀ : ℝ) (a b : ι) (T : Finset ι)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (ht₀' : t₀ ≤ 1)
    (ha : t a < 1) :
    0 < p a * restWeight p a b T * (1 - t a * (t₀ * ∏ i ∈ T, t i))
      + (1 - p a) * restWeight p a b T * (1 - (t₀ * ∏ i ∈ T, t i)) := by
  have hW := restWeight_pos p a b T hp0 hp1
  have hX1 := nonAdmit_le_one t₀ t T ht0 ht1 ht₀'
  have htaX : t a * (t₀ * ∏ i ∈ T, t i) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hX1 (ht0 a)) (by rwa [mul_one])
  have h1 : 0 < 1 - t a * (t₀ * ∏ i ∈ T, t i) := sub_pos.mpr htaX
  have h2 : 0 ≤ 1 - (t₀ * ∏ i ∈ T, t i) := sub_nonneg.mpr hX1
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (hp0 a) hW) h1)
    (mul_nonneg (mul_nonneg (sub_pos.mpr (hp1 a)).le hW.le) h2)

private theorem sumW_pos (p : ι → ℝ) (a b : ι)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    0 < sumW p a b := by
  unfold sumW
  refine sum_pos (fun T _ => restWeight_pos p a b T hp0 hp1) ?_
  exact ⟨∅, empty_mem_restSets a b⟩

private theorem sumWX_pos (p t : ι → ℝ) (t₀ : ℝ) (a b : ι)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (ht0 : ∀ i, 0 ≤ t i) (ht₀ : 0 < t₀) :
    0 < sumWX p t t₀ a b := by
  unfold sumWX
  refine sum_pos' (fun T _ => mul_nonneg (restWeight_pos p a b T hp0 hp1).le
    (nonAdmit_nonneg t₀ t T ht0 ht₀)) ?_
  refine ⟨∅, empty_mem_restSets a b, ?_⟩
  rw [nonAdmit_empty]
  exact mul_pos (restWeight_pos p a b ∅ hp0 hp1) ht₀

/-- **Berkson's inequality** (Berkson 1946). Under the independent population disease law
(`diseaseSetProb`), let the diseases occur independently with incidences `p_i ∈ (0, 1)` and
probabilities `t_i ∈ [0, 1]` of not triggering admission, let `t₀ ∈ (0, 1]`, and let `a ≠ b` be
two diseases with `t_a < 1` and `t_b < 1` (each raises the admission probability). Then among
admitted persons, disease `a` is strictly less frequent among those with disease `b` than among
those without it: `hospitalFrequency (b ∈ S) a < hospitalFrequency (b ∉ S) a`.

Source: Berkson (1946); derived from his selection model. -/
public theorem hospitalFrequency_lt (p t : ι → ℝ) (t₀ : ℝ) (hp0 : ∀ i, 0 < p i)
    (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (ht₀ : 0 < t₀)
    (ht₀' : t₀ ≤ 1) (a b : ι) (hab : a ≠ b) (ha : t a < 1) (hb : t b < 1) :
    hospitalFrequency p t₀ t (fun S => b ∈ S) a < hospitalFrequency p t₀ t (fun S => b ∉ S) a := by
  have hraw1 := hospitalFrequency_eq_sum_erase p t t₀ a (fun T => b ∈ T)
  have hraw2 := hospitalFrequency_eq_sum_erase p t t₀ a (fun T => b ∉ T)
  have hfreq1 : hospitalFrequency p t₀ t (fun S => b ∈ S) a
      = numWith p t t₀ a b / denWith p t t₀ a b := by
    have hpair : hospitalFrequency p t₀ t (fun S => (fun T => b ∈ T) (S.erase a)) a
        = numWith' p t t₀ a b / denWith' p t t₀ a b := hraw1
    rw [freq_congr_mem p t t₀ a b hab, hpair, num_reindex p t t₀ a b hab,
      den_reindex p t t₀ a b hab, mul_div_mul_left _ _ (hp0 b).ne']
  have hfreq2 : hospitalFrequency p t₀ t (fun S => b ∉ S) a
      = numWithout p t t₀ a b / denWithout p t t₀ a b := by
    have hpair : hospitalFrequency p t₀ t (fun S => (fun T => b ∉ T) (S.erase a)) a
        = numWithout' p t t₀ a b / denWithout' p t t₀ a b := hraw2
    rw [freq_congr_nomem p t t₀ a b hab, hpair, num_noreindex p t t₀ a b hab,
      den_noreindex p t t₀ a b hab, mul_div_mul_left _ _ (sub_pos.mpr (hp1 b)).ne']
  have hS0 : 0 < sumW p a b := sumW_pos p a b hp0 hp1
  have hS1 : 0 < sumWX p t t₀ a b := sumWX_pos p t t₀ a b hp0 hp1 ht0 ht₀
  have hD1 : 0 < denWith p t t₀ a b := by
    unfold denWith
    refine sum_pos (fun T _ => den_mem_pos p t t₀ a b T hp0 hp1 ht0 ht1 ht₀ ht₀' hb) ?_
    exact ⟨∅, empty_mem_restSets a b⟩
  have hD2 : 0 < denWithout p t t₀ a b := by
    unfold denWithout
    refine sum_pos (fun T _ => den_nomem_pos p t t₀ a b T hp0 hp1 ht0 ht1 ht₀' ha) ?_
    exact ⟨∅, empty_mem_restSets a b⟩
  have hM : 0 < (p a * (1 - p a) * (1 - t a) * (1 - t b)) * sumW p a b * sumWX p t t₀ a b :=
    mul_pos (mul_pos
      (mul_pos (mul_pos (mul_pos (hp0 a) (sub_pos.mpr (hp1 a))) (sub_pos.mpr ha))
        (sub_pos.mpr hb)) hS0) hS1
  have hcross : numWith p t t₀ a b * denWithout p t t₀ a b
      - numWithout p t t₀ a b * denWith p t t₀ a b
      = -((p a * (1 - p a) * (1 - t a) * (1 - t b)) * sumW p a b * sumWX p t t₀ a b) := by
    rw [num_mem_eq p t t₀ a b, den_mem_eq p t t₀ a b, num_nomem_eq p t t₀ a b,
      den_nomem_eq p t t₀ a b]
    ring
  rw [hfreq1, hfreq2, div_lt_div_iff₀ hD1 hD2, ← sub_neg, hcross]
  exact neg_lt_zero.mpr hM

end Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyLt

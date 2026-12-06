/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.ClaimRatios
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pooled claim frequency, mean severity and loss cost

Observe finitely many disjoint classes of risks, at least one, through their claim records
`r j` (`Domains.Economics.Actuarial.ClaimRecord`), with earned exposures `e_j > 0`, claim counts
`n_j` and total losses `L_j`. Pooling them gives a claim record `ClaimRecord.pooled r` with earned
exposure `E = ∑_j e_j`, claim count `N = ∑_j n_j` and, as recorded losses, the losses of all the
classes' claims. `pooled_frequency_severity_lossCost` states its claim ratios in terms of the
classes' ratios: the pooled frequency `N / E` and loss cost `L / E` are the averages of the class
frequencies `f_j` and loss costs `c_j` weighted by the exposure shares `e_j / E`; when `N > 0`, the
pooled mean severity `L / N` is the average of the mean severities `s_j` of the classes with
claims weighted by the claim shares `n_j / N`; whenever the pooled mean severity is defined, the
pooled loss cost is the pooled frequency times it; and a portfolio of claim-free classes has
pooled frequency and loss cost `0` and no pooled mean severity.

## Main definitions

* `Domains.Economics.Actuarial.ClaimRecord.pooled`: the claim record of the pooled classes.

## Main results

* `Domains.Economics.Actuarial.ClaimRecord.pooled_frequency_severity_lossCost`: **Pooled ratios as
  weighted averages of class ratios**.

## Implementation notes

The classes are indexed by a nonempty finite type, so that the pooled exposure is positive. The
claims of the pooled record are those of the classes, listed in an order given by
`Fintype.equivFinOfCardEq`; the ratios depend only on the total loss, which is `∑_j L_j` for any
order. The undocumented lemmas `exposure_pooled`, `count_pooled` and `totalLoss_pooled` give the
pooled totals. As in `Domains.Economics.Actuarial.ClaimRatios`, a mean severity is
an `Option ℝ`, `none` for no claims; the claim-weighted average is stated for any reals `s_j`
that are the mean severities of the classes with claims, and sums only over those classes. The
identities are accounting identities: the theorem takes no assumption on how claims arise.

## References

* G. Werner and C. Modlin, *Basic Ratemaking*, 5th ed., Casualty Actuarial Society (2016):
  ch. 1, "Basic Insurance Ratios" (pp. 7–8).
-/

@[expose] public section

namespace Domains.Economics.Actuarial

namespace ClaimRecord

variable {ι : Type*} [Fintype ι]

/-- **Pooled claim record of finitely many classes.** For a nonempty finite type `ι` and claim
records `r j`, the claim record with earned exposure `∑_j e_j`, claim count `∑_j n_j`, and as
recorded losses the losses `x_{jk}` of all the claims `(j, k)` of all the records, each once,
listed in a fixed enumeration of the claims `(j, k)`; its ratios depend only on its earned
exposure, claim count and total loss. For disjoint classes observed on a common basis, it is the
claim record of their union.

Source: introduced here. -/
noncomputable def pooled [Nonempty ι] (r : ι → ClaimRecord) : ClaimRecord where
  exposure := ∑ j, (r j).exposure
  exposure_pos := Finset.sum_pos (fun j _ => (r j).exposure_pos) Finset.univ_nonempty
  count := ∑ j, (r j).count
  loss k :=
    (r ((Fintype.equivFinOfCardEq (α := (j : ι) × Fin (r j).count) (by simp)).symm k).1).loss
      ((Fintype.equivFinOfCardEq (α := (j : ι) × Fin (r j).count) (by simp)).symm k).2
  loss_nonneg _ := (r _).loss_nonneg _

theorem exposure_pooled [Nonempty ι] (r : ι → ClaimRecord) :
    (pooled r).exposure = ∑ j, (r j).exposure := rfl

theorem count_pooled [Nonempty ι] (r : ι → ClaimRecord) :
    (pooled r).count = ∑ j, (r j).count := rfl

theorem totalLoss_pooled [Nonempty ι] (r : ι → ClaimRecord) :
    (pooled r).totalLoss = ∑ j, (r j).totalLoss := by
  unfold totalLoss
  rw [← Fintype.sum_sigma' (fun j k => (r j).loss k)]
  exact Equiv.sum_comp (Fintype.equivFinOfCardEq (α := (j : ι) × Fin (r j).count)
    (by simp [pooled])).symm (fun p => (r p.1).loss p.2)

-- A class with no claims has total loss `0`.
private theorem totalLoss_eq_zero (s : ClaimRecord) (h : s.count = 0) : s.totalLoss = 0 := by
  obtain ⟨e, he, n, x, hx⟩ := s
  subst h
  simp [totalLoss]

/-- **Pooled ratios as weighted averages of class ratios.** Let `ι` be a nonempty finite type and
`r j` claim records with earned exposures `e_j`, claim counts `n_j` and total losses `L_j`; write
`E = ∑_j e_j` and `N = ∑_j n_j`. Then:

1. the pooled record has earned exposure `E`, claim count `N` and total loss `∑_j L_j`;
2. its frequency is `∑_j (e_j / E) f_j`, where `f_j` is the frequency of `r j`;
3. its loss cost is `∑_j (e_j / E) c_j`, where `c_j` is the loss cost of `r j`;
4. if `N > 0`, then for all reals `s_j` such that `s_j` is the mean severity of `r j` whenever
   `n_j > 0`, its mean severity is `∑_{j : n_j > 0} (n_j / N) s_j`;
5. for every real `s`, if its mean severity is `s`, then its loss cost is its frequency times `s`;
6. if `n_j = 0` for every `j`, then its frequency and loss cost are `0` and it has no mean
   severity.

The source's version: Werner and Modlin write that frequency "is normally calculated as" the
number of claims divided by the number of exposures, that severity "is calculated as" the losses
divided by the number of claims, and that pure premium (loss cost) "is calculated as" the losses
divided by the number of exposures, which they also write as frequency times severity.

Source: G. Werner and C. Modlin, *Basic Ratemaking*, 5th ed., Casualty Actuarial Society (2016),
ch. 1, "Basic Insurance Ratios": "Frequency" and "Severity", p. 7, and "Pure Premium (or Loss
Cost)", p. 8, for item 5 applied to the pooled totals. Derived here: the weighted averages of
items 2–4, and items 1 and 6. -/
theorem pooled_frequency_severity_lossCost [Nonempty ι] (r : ι → ClaimRecord) :
    ((pooled r).exposure = ∑ j, (r j).exposure ∧ (pooled r).count = ∑ j, (r j).count ∧
      (pooled r).totalLoss = ∑ j, (r j).totalLoss) ∧
    (pooled r).frequency = ∑ j, (r j).exposure / (∑ i, (r i).exposure) * (r j).frequency ∧
    (pooled r).lossCost = ∑ j, (r j).exposure / (∑ i, (r i).exposure) * (r j).lossCost ∧
    (0 < ∑ j, (r j).count → ∀ s : ι → ℝ, (∀ j, 0 < (r j).count → (r j).severity = some (s j)) →
      (pooled r).severity = some (∑ j ∈ Finset.univ.filter (fun j => 0 < (r j).count),
        ((r j).count : ℝ) / ((∑ i, (r i).count : ℕ) : ℝ) * s j)) ∧
    (∀ s : ℝ, (pooled r).severity = some s → (pooled r).lossCost = (pooled r).frequency * s) ∧
    ((∀ j, (r j).count = 0) →
      (pooled r).frequency = 0 ∧ (pooled r).lossCost = 0 ∧ (pooled r).severity = none) := by
  have hE : (0 : ℝ) < ∑ i, (r i).exposure := (pooled r).exposure_pos
  refine ⟨⟨rfl, rfl, totalLoss_pooled r⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- the exposure shares weight the frequencies
    change (((∑ j, (r j).count : ℕ)) : ℝ) / (∑ i, (r i).exposure) = _
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (r j).exposure_pos
    rw [frequency]
    field_simp
  · -- the exposure shares weight the loss costs
    change (pooled r).totalLoss / (∑ i, (r i).exposure) = _
    rw [totalLoss_pooled, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (r j).exposure_pos
    rw [lossCost]
    field_simp
  · -- the claim shares of the classes with claims weight their mean severities
    intro hN s hs
    rw [severity_of_pos (pooled r) hN, count_pooled, totalLoss_pooled]
    congr 1
    have hN' : (0 : ℝ) < ((∑ i, (r i).count : ℕ) : ℝ) := by exact_mod_cast hN
    rw [← Finset.sum_filter_of_ne (p := fun j => 0 < (r j).count) (fun j _ hj => by
      by_contra hc
      exact hj (totalLoss_eq_zero (r j) (by omega))), Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : 0 < (r j).count := (Finset.mem_filter.1 hj).2
    have hsj : s j = (r j).totalLoss / (r j).count := by
      have := (hs j hj').symm.trans (severity_of_pos (r j) hj')
      exact Option.some_injective _ this
    have hnj : (0 : ℝ) < (r j).count := by exact_mod_cast hj'
    rw [hsj]
    field_simp
  · -- whenever the pooled mean severity is defined, the loss cost factors through it
    intro s hs
    have hN : (pooled r).count ≠ 0 := fun h0 => by
      rw [(severity_eq_none_iff _).2 h0] at hs
      exact Option.some_ne_none s hs.symm
    have hsv := (severity_of_pos (pooled r) (Nat.pos_of_ne_zero hN)).symm.trans hs
    obtain rfl := Option.some_injective _ hsv
    have hN' : ((pooled r).count : ℝ) ≠ 0 := by exact_mod_cast hN
    have hE' := (pooled r).exposure_pos
    rw [lossCost, frequency]
    field_simp
  · -- a portfolio of claim-free classes
    intro h0
    have hc : (pooled r).count = 0 := by
      rw [count_pooled]
      exact Finset.sum_eq_zero fun j _ => h0 j
    have hL : (pooled r).totalLoss = 0 := by
      rw [totalLoss_pooled]
      exact Finset.sum_eq_zero fun j _ => totalLoss_eq_zero (r j) (h0 j)
    refine ⟨?_, ?_, (severity_eq_none_iff _).2 hc⟩
    · rw [frequency, hc]
      simp
    · rw [lossCost, hL]
      simp

end ClaimRecord

end Domains.Economics.Actuarial

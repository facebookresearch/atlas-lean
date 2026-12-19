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

open MeasureTheory Real
open scoped ENNReal

/-- **One-shot fixed-length source coding.** For an arbitrary discrete source and a $k$-bit
budget there are an encoder and decoder for which, for every $\tau>0$, the error probability
is at most $\Pr[-\log_2 p(X)>k-\tau]+2^{-\tau}$. The decoder may produce an incorrect
symbol. The probability event is written as a strict threshold on atom mass, including all
zero-mass symbols without assigning them a real logarithm.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §11.1, Theorem 11.5, (11.1), pp. 215–216, bounds optimal undetectable error
for each positive threshold; see also Remark 11.1, pp. 213–214. The proof here uses one
deterministic code for all thresholds, including at a zero-bit budget: it encodes injectively
the atoms of mass at least the reciprocal of the codebook size.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem one_shot_source_compression {A : Type*} (p : PMF A) (k : ℕ) :
    ∃ (f : A → Fin (2^k)) (g : Fin (2^k) → A), ∀ τ : ℝ, 0 < τ →
      (p.toOuterMeasure {x | g (f x) ≠ x}).toReal ≤
        (p.toOuterMeasure {x | (p x).toReal < (2:ℝ)^(τ-k)}).toReal + (2:ℝ)^(-τ) := by
  classical
  let N := 2^k
  have hN : 0 < N := by dsimp [N]; positivity
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (N : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)
  obtain ⟨hfin,hcard⟩ := ENNReal.finset_card_const_le_le_of_tsum_le ENNReal.one_ne_top
    p.tsum_coe.le hz
  let S := {x : A | (N:ℝ≥0∞)⁻¹ ≤ p x}
  let : Fintype S := hfin.fintype
  have hc : Fintype.card S ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, Set.ncard_eq_toFinset_card _ hfin]
    simpa only [one_div, inv_inv, Nat.cast_le] using hcard
  let e : S ↪ Fin N := Classical.choice (Function.Embedding.nonempty_of_card_le hc)
  let x₀ := p.support_nonempty.choose
  let f (x : A) : Fin N := if hx : x ∈ S then e ⟨x,hx⟩ else ⟨0,hN⟩
  let g (j : Fin N) := if hj : ∃ x, e x = j then hj.choose.val else x₀
  have recovers (x : A) (hx : x ∈ S) : g (f x) = x := by
    let z : S := ⟨x,hx⟩
    have h : ∃ w, e w = e z := ⟨z,rfl⟩
    change g (f x) = _
    rw [show f x = e z by simp [f,hx,z]]
    simp only [g, dite_eq_left h]; exact congrArg Subtype.val (e.injective h.choose_spec)
  refine ⟨f,g,fun τ hτ => ?_⟩
  have hth : ((N:ℝ)⁻¹) ≤ (2:ℝ)^(τ-k) := by
    have he : (N:ℝ)⁻¹ = (2:ℝ)^(-(k:ℝ)) := by simp [N, rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [he]; apply rpow_le_rpow_of_exponent_le (by norm_num); linarith
  have hsub : {x | g (f x) ≠ x} ⊆ {x | (p x).toReal < (2:ℝ)^(τ-k)} := by
    intro x hx
    apply lt_of_lt_of_le _ hth
    have hlt : p x < (N:ℝ≥0∞)⁻¹ := lt_of_not_ge (fun h => hx (recovers x h))
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast] using
      (ENNReal.toReal_lt_toReal (p.apply_ne_top x) (ENNReal.inv_ne_top.mpr hn)).mpr hlt
  have htotal : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
  exact (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq htotal))
    (p.toOuterMeasure.mono hsub)).trans
    (le_add_of_nonneg_right (rpow_nonneg (by norm_num) _))

end InformationTheory

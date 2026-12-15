/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic

namespace InformationTheory

open Finset

/-- **Expurgating a code from average to maximal error.** Consider $M>0$ equiprobable messages,
a deterministic encoder, a channel with a probability mass function on outputs for each input,
and a decoder that returns one of the messages. For $0<\tau<1$ and $\epsilon\ge0$, if the
average error is at most $(1-\tau)\epsilon$, at least $\tau M$ messages can be retained using
their original encoder and a decoder into the retained set, with error at most $\epsilon$ for
each retained message. For the original code, if every message has error at most $\epsilon$,
then its average error is also at most $\epsilon$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003); online version 7.2, ch. 10, p. 167, Fig. 10.5.
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §19.1, Theorem 19.4 and its proof, pp. 374–375,
bounds the per-message errors by discarding those exceeding the threshold, retaining at least
a fraction $\tau$ from the given average-error bound. The explicit subcode and decoder
formulation, including zero error, and its proof here are this formalization’s own.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem channel_expurgation {X Y : Type*} {M : ℕ} (hM : 0 < M)
    (W : X → PMF Y) (E : Fin M → X) (g : Y → Fin M) {τ ε : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (hε : 0 ≤ ε) :
    let e := fun m => ((W (E m)).toOuterMeasure {y | g y ≠ m}).toReal
    ((∑ m, e m) / M ≤ (1-τ)*ε → ∃ S : Finset (Fin M), τ*M ≤ S.card ∧
      ∃ g' : Y → S, ∀ m : S, ((W (E m.val)).toOuterMeasure {y | g' y ≠ m}).toReal ≤ ε) ∧
    ((∀ m, e m ≤ ε) → (∑ m, e m) / M ≤ ε) := by
  classical
  let e := fun m => ((W (E m)).toOuterMeasure {y | g y ≠ m}).toReal
  have hn : (0:ℝ) < M := by exact_mod_cast hM
  constructor
  · intro h
    change (∑ m, e m) / M ≤ (1-τ)*ε at h
    have havg := (div_le_iff₀ hn).mp h
    let S := univ.filter fun m => e m ≤ ε
    have card : τ*M ≤ (S.card:ℝ) := by
      by_cases h0 : ε = 0
      · subst ε
        have hzero : ∑ m, e m = 0 := le_antisymm (by simpa using havg)
          (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        have hall := (sum_eq_zero_iff_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).mp hzero
        have eq : S = univ := by
          apply Finset.eq_univ_of_forall; intro m
          exact mem_filter.mpr ⟨mem_univ _, (hall m (mem_univ m)).le⟩
        rw [eq, card_univ, Fintype.card_fin]
        exact mul_le_of_le_one_left hn.le hτ.2.le
      · have hlo : (Sᶜ.card:ℝ) * ε ≤ ∑ m, e m := calc
          _ = ∑ _m ∈ Sᶜ, ε := by simp [nsmul_eq_mul]
          _ ≤ ∑ m ∈ Sᶜ, e m := sum_le_sum fun m hm => by
            have hh : ¬ e m ≤ ε := by simpa [S] using hm
            exact (lt_of_not_ge hh).le
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun _ _ _ => ENNReal.toReal_nonneg)
        have hc : Sᶜ.card + S.card = M := by rw [card_compl_add_card, Fintype.card_fin]
        have hc' : (Sᶜ.card:ℝ) + S.card = M := by exact_mod_cast hc
        apply (le_of_mul_le_mul_right _ (lt_of_le_of_ne hε (Ne.symm h0)))
        nlinarith only [havg, hlo, congrArg (· * ε) hc']
    have hs : S.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hτ.1 hn).trans_le card)
    let g' := fun y => if hy : g y ∈ S then (⟨g y,hy⟩ : S) else ⟨hs.choose,hs.choose_spec⟩
    refine ⟨S,card,g',fun m => ?_⟩
    have hsub : {y | g' y ≠ m} ⊆ {y | g y ≠ m.val} := by
      intro y hbad heq
      have hy : g y ∈ S := heq ▸ m.property
      exact hbad (Subtype.ext (by simpa [g',hy] using heq))
    have hb : (W (E m.val)).toOuterMeasure {y | g y ≠ m.val} ≤ 1 :=
      ((W (E m.val)).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
        (((W (E m.val)).toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _))
    exact (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hb)
      ((W (E m.val)).toOuterMeasure.mono hsub)).trans (mem_filter.mp m.property).2
  · intro h
    apply (div_le_iff₀ hn).mpr
    exact (sum_le_sum fun m _ => h m).trans_eq (by simp [nsmul_eq_mul, mul_comm])

end InformationTheory

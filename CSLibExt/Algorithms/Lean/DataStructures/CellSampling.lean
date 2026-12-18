/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cell-sampling lemma

For a static cell-probe structure, a uniformly random set of `Δ` cell addresses contains all
addresses probed by a fixed query with probability at least `((Δ - t) / S) ^ t`. Averaging over
the queries gives one sample that captures a large fraction of them, and a captured query
answers correctly from the sampled cells alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

universe u

/-- The set of distinct addresses read or written when `program` runs on `memory`, following
adaptive reads and the memory updates made by writes. -/
def Program.probedAddresses {cells width : Nat} {α : Type u}
    (program : Program cells width α) (memory : Memory cells width) : Finset (Fin cells) :=
  match program with
  | .pure _ => ∅
  | .read address next =>
    insert address ((next (memory address)).probedAddresses memory)
  | .write address value next =>
    insert address (next.probedAddresses (Function.update memory address value))
termination_by structural program

/-- The fraction of the `Δ`-element address sets that contain every address probed when
`program` runs on `memory`, in real arithmetic. When `S < Δ` there are no such sets, and the
value is zero, since division by zero is zero. -/
noncomputable def cellSampleProbability {S w : Nat} {A : Type u} (program : Program S w A)
    (memory : Memory S w) (Δ : Nat) : ℝ :=
  let samples := (Finset.univ : Finset (Fin S)).powersetCard Δ
  ((samples.filter fun C => program.probedAddresses memory ⊆ C).card : ℝ) /
    (samples.card : ℝ)

/-- The queries whose programs, run on `memory`, probe only addresses in `C`. -/
noncomputable def capturedQueries {S w : Nat} {Q A : Type u} [Fintype Q]
    (programs : Q → Program S w A) (memory : Memory S w)
    (C : Finset (Fin S)) : Finset Q := by
  classical
  exact Finset.univ.filter fun q => (programs q).probedAddresses memory ⊆ C

namespace Program

variable {cells width : Nat} {α : Type u}

/-- The number of distinct addresses probed when `program` runs on `memory` is at most the
number of probes of that run. -/
theorem card_probedAddresses_le_probes (program : Program cells width α)
    (memory : Memory cells width) :
    (program.probedAddresses memory).card ≤ (program.run memory).probes := by
  induction program generalizing memory with
  | pure result => simp [probedAddresses, run]
  | read address next ih =>
    simp only [probedAddresses, run]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih _ memory) 1)
  | write address value next ih =>
    simp only [probedAddresses, run]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

/-- If `memory'` agrees with `memory` on every address probed when `program` runs on `memory`,
then the runs on the two memories return the same result. -/
theorem run_result_eq_of_eqOn_probedAddresses (program : Program cells width α)
    (memory memory' : Memory cells width)
    (h : ∀ address ∈ program.probedAddresses memory, memory' address = memory address) :
    (program.run memory').result = (program.run memory).result := by
  induction program generalizing memory memory' with
  | pure result => rfl
  | read address next ih =>
    simp only [probedAddresses] at h
    have ha : memory' address = memory address := h address (Finset.mem_insert_self _ _)
    simp only [run, ha]
    exact ih _ memory memory' fun b hb => h b (Finset.mem_insert_of_mem hb)
  | write address value next ih =>
    simp only [probedAddresses] at h
    simp only [run]
    apply ih
    intro b hb
    by_cases hba : b = address
    · subst hba
      simp
    · simp only [Function.update_of_ne hba]
      exact h b (Finset.mem_insert_of_mem hb)

end Program

/-- For a set `K` of at most `Δ` of the `S` addresses, exactly
`(S - K.card).choose (Δ - K.card)` of the `Δ`-element address sets contain `K`. -/
theorem card_powersetCard_filter_superset {S : Nat} (K : Finset (Fin S)) (Δ : Nat)
    (hK : K.card ≤ Δ) :
    (((Finset.univ : Finset (Fin S)).powersetCard Δ).filter fun C => K ⊆ C).card =
      (S - K.card).choose (Δ - K.card) := by
  classical
  have hcompl : (Finset.univ \ K).card = S - K.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
  rw [← hcompl, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun C => C \ K) (fun D => D ∪ K) ?_ ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hC ⊢
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hC.2, hC.1.2]
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hD ⊢
    have hdisj : Disjoint D K := (Finset.subset_sdiff.mp hD.1).2
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj, hD.2]
    omega
  · intro C hC
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hC
    exact Finset.sdiff_union_of_subset hC.2
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hD
    exact Finset.union_sdiff_cancel_right (Finset.subset_sdiff.mp hD.1).2

/-- For a set `K` of at most `t` of the `S` addresses with `t ≤ Δ ≤ S`, the fraction of the
`Δ`-element address sets that contain `K` is at least `((Δ - t) / S) ^ t` in real arithmetic,
where division by zero is zero. -/
theorem pow_le_card_superset_div {S : Nat} (K : Finset (Fin S)) (t Δ : Nat)
    (hKt : K.card ≤ t) (htΔ : t ≤ Δ) (hΔS : Δ ≤ S) :
    (((Δ : ℝ) - (t : ℝ)) / (S : ℝ)) ^ t ≤
      ((((Finset.univ : Finset (Fin S)).powersetCard Δ).filter fun C => K ⊆ C).card : ℝ) /
        (((Finset.univ : Finset (Fin S)).powersetCard Δ).card : ℝ) := by
  set k := K.card with hk
  have hkΔ : k ≤ Δ := hKt.trans htΔ
  have hkS : k ≤ S := hkΔ.trans hΔS
  rw [card_powersetCard_filter_superset K Δ hkΔ, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  -- The ratio of binomial coefficients is a ratio of descending factorials.
  have hmul : (S.choose Δ : ℝ) * (Δ.choose k : ℝ) = (S.choose k : ℝ) *
      ((S - k).choose (Δ - k) : ℝ) := by
    exact_mod_cast Nat.choose_mul hkΔ
  have hSΔ : (0 : ℝ) < S.choose Δ := by exact_mod_cast Nat.choose_pos hΔS
  have hSk : (0 : ℝ) < S.choose k := by exact_mod_cast Nat.choose_pos hkS
  have hratio : ((S - k).choose (Δ - k) : ℝ) / (S.choose Δ : ℝ) =
      (Δ.descFactorial k : ℝ) / (S.descFactorial k : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [mul_div_mul_left _ _ hfac.ne', div_eq_div_iff hSΔ.ne' hSk.ne']
    linarith [hmul]
  rw [hratio]
  set a : ℝ := ((Δ : ℝ) - (t : ℝ)) / (S : ℝ) with ha
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr (by exact_mod_cast htΔ)) (Nat.cast_nonneg _)
  have ha1 : a ≤ 1 := by
    rcases Nat.eq_zero_or_pos S with hS | hS
    · simp [ha, hS]
    · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      have : (Δ : ℝ) ≤ S := by exact_mod_cast hΔS
      linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  calc a ^ t ≤ a ^ k := pow_le_pow_of_le_one ha0 ha1 hKt
    _ ≤ ((Δ + 1 - k : Nat) : ℝ) ^ k / (S : ℝ) ^ k := by
      rw [ha, div_pow]
      have hle : (Δ : ℝ) - t ≤ ((Δ + 1 - k : Nat) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        have : (k : ℝ) ≤ t := by exact_mod_cast hKt
        linarith
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast htΔ)) hle k)
        (pow_nonneg (Nat.cast_nonneg _) k)
    _ ≤ (Δ.descFactorial k : ℝ) / (S.descFactorial k : ℝ) := by
      have hpos : (0 : ℝ) < S.descFactorial k := by
        exact_mod_cast Nat.descFactorial_pos.mpr hkS
      have hnum : ((Δ + 1 - k : Nat) : ℝ) ^ k ≤ Δ.descFactorial k := by
        exact_mod_cast Nat.pow_sub_le_descFactorial Δ k
      have hden : (S.descFactorial k : ℝ) ≤ (S : ℝ) ^ k := by
        exact_mod_cast Nat.descFactorial_le_pow S k
      calc ((Δ + 1 - k : Nat) : ℝ) ^ k / (S : ℝ) ^ k
          ≤ ((Δ + 1 - k : Nat) : ℝ) ^ k / (S.descFactorial k : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) k) hpos hden
        _ ≤ (Δ.descFactorial k : ℝ) / (S.descFactorial k : ℝ) :=
            div_le_div_of_nonneg_right hnum hpos.le

/-- **A fixed-size cell sample captures many queries of a static data structure.**
Let $f(d,q)$ be the required answer to query $q$ on input $d$. The structure has $S$ cells of
$w$ bits, with $S\le 2^w$, and answers every query in a finite set $Q$ using at most $t$ read or
write probes, counting repeats. Fix an input $d$ and suppose $2t\le\Delta\le S$.

Choose $C$ uniformly among the sets of exactly $\Delta$ addresses. A query is captured if all
addresses probed on the preprocessed memory for $d$ lie in $C$. Each fixed query is captured with
probability at least $((\Delta-t)/S)^t$, which is at least $(\Delta/(2S))^t$. Some such $C$
captures at least $|Q|(\Delta/(2S))^t$ queries. Each captured query $q$ returns $f(d,q)$ on every
initial memory agreeing with the preprocessed memory on $C$.

`Program.probedAddresses` follows adaptive reads and updates memory after writes. It counts each
address once; `Program.run` counts every probe. `cellSampleProbability` is the fraction of the
samples containing all the probed addresses, and `capturedQueries` is the set of captured queries.
The bounds use real arithmetic, with division by zero equal to zero and zeroth powers equal to one.
Empty memory ($S=\Delta=t=0$), zero probes, zero-width words and an empty query set are allowed.

Source: R. Panigrahy, K. Talwar and U. Wieder, "Lower Bounds on Near Neighbor Search via Metric
Expansion", FOCS 2010, arXiv:1005.0418v1, §2.1, proof of Theorem 2.1 (cell-sampling method).

Source: K. G. Larsen, "Higher Cell Probe Lower Bounds for Evaluating Polynomials", FOCS 2012
(background on cell-probe lower bounds). -/
theorem cellSampling {D Q A : Type u} [Fintype Q] (f : D × Q → A)
    (S w t Δ : Nat) (dataStructure : staticCellProbeStructure D Q A f S w t) (d : D)
    (hΔ_lower : 2 * t ≤ Δ) (hΔ_upper : Δ ≤ S) :
    (∀ q : Q, (((Δ : ℝ) - (t : ℝ)) / (S : ℝ)) ^ t ≤
      cellSampleProbability (dataStructure.val.2 q) (dataStructure.val.1 d) Δ) ∧
    ((Δ : ℝ) / (2 * (S : ℝ))) ^ t ≤ (((Δ : ℝ) - (t : ℝ)) / (S : ℝ)) ^ t ∧
    ∃ C : Finset (Fin S), C.card = Δ ∧
      (Fintype.card Q : ℝ) * ((Δ : ℝ) / (2 * (S : ℝ))) ^ t ≤
        ((capturedQueries dataStructure.val.2 (dataStructure.val.1 d) C).card : ℝ) ∧
      ∀ q ∈ capturedQueries dataStructure.val.2 (dataStructure.val.1 d) C,
        ∀ memory : Memory S w, (∀ address ∈ C, memory address = dataStructure.val.1 d address) →
          ((dataStructure.val.2 q).run memory).result = f (d, q) := by
  classical
  set memory₀ := dataStructure.val.1 d with hmemory₀
  set programs := dataStructure.val.2 with hprograms
  set samples := (Finset.univ : Finset (Fin S)).powersetCard Δ with hsamples
  set a : ℝ := ((Δ : ℝ) - (t : ℝ)) / (S : ℝ) with ha
  have htΔ : t ≤ Δ := by omega
  have hcorrect : ∀ q, ((programs q).run memory₀).probes ≤ t ∧
      ((programs q).run memory₀).result = f (d, q) := fun q => dataStructure.property.2 d q
  -- Each fixed query is captured with probability at least `a ^ t`.
  have hprob : ∀ q : Q, a ^ t ≤ cellSampleProbability (programs q) memory₀ Δ := fun q =>
    pow_le_card_superset_div _ t Δ
      ((Program.card_probedAddresses_le_probes _ _).trans (hcorrect q).1) htΔ hΔ_upper
  -- The weaker power bound.
  have hweak : ((Δ : ℝ) / (2 * (S : ℝ))) ^ t ≤ a ^ t := by
    rw [← div_div]
    refine pow_le_pow_left₀ (by positivity) ?_ t
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : (2 * t : ℝ) ≤ Δ := by exact_mod_cast hΔ_lower
    linarith
  refine ⟨hprob, hweak, ?_⟩
  have hsamples_pos : (0 : ℝ) < samples.card := by
    rw [hsamples, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hΔ_upper
  have hsamples_ne : samples.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hsamples_pos
  -- Double counting: the captured-query counts sum to the per-query capture counts.
  have hdouble : ∑ C ∈ samples,
      ((capturedQueries programs memory₀ C).card : ℝ) =
      ∑ q : Q, ((samples.filter fun C => (programs q).probedAddresses memory₀ ⊆ C).card : ℝ) := by
    simp only [capturedQueries, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hsum : ∑ _C ∈ samples, (Fintype.card Q : ℝ) * a ^ t ≤
      ∑ C ∈ samples, ((capturedQueries programs memory₀ C).card : ℝ) := by
    rw [hdouble, Finset.sum_const, nsmul_eq_mul]
    calc (samples.card : ℝ) * ((Fintype.card Q : ℝ) * a ^ t)
        = ∑ _q : Q, a ^ t * (samples.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ ∑ q : Q,
          ((samples.filter fun C => (programs q).probedAddresses memory₀ ⊆ C).card : ℝ) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have := hprob q
          rw [cellSampleProbability, le_div_iff₀ hsamples_pos] at this
          exact this
  obtain ⟨C, hC, hCbound⟩ := Finset.exists_le_of_sum_le hsamples_ne hsum
  refine ⟨C, (Finset.mem_powersetCard.mp hC).2, hCbound.trans' ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hweak (Nat.cast_nonneg _)
  · intro q hq memory hmemory
    have hsub : (programs q).probedAddresses memory₀ ⊆ C := by
      simpa [capturedQueries] using hq
    rw [Program.run_result_eq_of_eqOn_probedAddresses (programs q) memory₀ memory
      fun b hb => hmemory b (hsub hb)]
    exact (hcorrect q).2

end Cslib.Algorithms.Lean.CellProbe

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordValues
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bounds on expected finite-word sums

`Cslib.Automata.WordProbability.sum_expectation_mem_Icc` proves the finite-word sum bound
in Remark 1 of Michaliszyn and Otop, *Non-deterministic weighted automata evaluated over
Markov chains*, §2.1.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

namespace StoppingSource

variable (M : StoppingSource α S)

/-- One emission, with a payoff at the resulting live state. -/
private noncomputable def advance (f : S → ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  ∑ e : α × S, M.row s (some e) * f e.2

private theorem advance_mono : Monotone M.advance :=
  fun _ _ h _ => Finset.sum_le_sum fun e _ => mul_le_mul_right (h e.2) _

private theorem advance_add (f g : S → ℝ≥0∞) : M.advance (f + g) = M.advance f + M.advance g := by
  funext s
  simp only [advance, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem iterate_advance_mul (n : ℕ) (r : ℝ≥0∞) (f : S → ℝ≥0∞) :
    M.advance^[n] (fun s => r * f s) = fun s => r * (M.advance^[n] f) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext s
    simp only [advance, Finset.mul_sum, mul_left_comm]

private theorem stop_add_advance_one (s : S) : M.row s none + M.advance 1 s = 1 := by
  simpa only [tsum_fintype, Fintype.sum_option, advance, Pi.one_apply, mul_one]
    using (M.row s).tsum_coe

-- The iterates with payoffs 1 and the stop probability describe survival to, and stopping
-- at, a given length, respectively.
private noncomputable def survival (n : ℕ) : S → ℝ≥0∞ := M.advance^[n] 1

private noncomputable def stopMass (n : ℕ) : S → ℝ≥0∞ :=
  M.advance^[n] (fun s => M.row s none)

private theorem stopMass_add_survival (n : ℕ) :
    M.stopMass n + M.survival (n + 1) = M.survival n := by
  induction n with
  | zero =>
    funext s
    exact M.stop_add_advance_one s
  | succ n ih =>
    simpa only [stopMass, survival, Function.iterate_succ_apply', ← M.advance_add]
      using congrArg M.advance ih

private theorem survival_antitone (s : S) : Antitone (fun n => M.survival n s) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← M.stopMass_add_survival n, Pi.add_apply]
  exact le_add_self

private theorem exists_stopMass_pos (s : S) : ∃ n, 0 < M.stopMass n s := by
  obtain ⟨t, hst, ht⟩ := M.reachesStop s
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, ht⟩
  | @head i j hij _ ih =>
    obtain ⟨a, ha⟩ := hij
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    have hle := Finset.single_le_sum
      (f := fun e : α × S => M.row i (some e) * M.stopMass n e.2)
      (fun _ _ => zero_le) (Finset.mem_univ (a, j))
    simpa only [stopMass, Function.iterate_succ_apply', advance] using
      (ENNReal.mul_pos ha.ne' hn.ne').trans_le hle

/-- A common block length has survival probability uniformly below one. -/
private theorem exists_survival_bound : ∃ N : ℕ, 0 < N ∧
    ∃ r : ℝ≥0∞, r < 1 ∧ ∀ s, M.survival N s ≤ r := by
  classical
  have h (s : S) : ∃ n, M.survival n s < 1 := by
    obtain ⟨n, hn⟩ := M.exists_stopMass_pos s
    have hle : M.survival (n + 1) s ≤ 1 := M.survival_antitone s (Nat.zero_le _)
    refine ⟨n + 1, ?_⟩
    calc
      _ < M.survival (n + 1) s + M.stopMass n s :=
        ENNReal.lt_add_right (hle.trans_lt ENNReal.one_lt_top).ne hn.ne'
      _ = M.survival n s := by
        rw [add_comm, ← Pi.add_apply, M.stopMass_add_survival n]
      _ ≤ 1 := M.survival_antitone s (Nat.zero_le _)
  choose n hn using h
  let N := Finset.univ.sup n + 1
  have hN (s : S) : M.survival N s < 1 :=
    (M.survival_antitone s ((Finset.le_sup (f := n) (Finset.mem_univ s)).trans
      (Nat.le_succ _))).trans_lt (hn s)
  exact ⟨N, Nat.succ_pos _, Finset.univ.sup (M.survival N),
    (Finset.sup_lt_iff (by simp)).mpr fun s _ => hN s, fun s => Finset.le_sup (Finset.mem_univ s)⟩

private theorem tsum_survival_lt_top (s : S) : (∑' n, M.survival n s) < ⊤ := by
  obtain ⟨N, hN, r, hr, hsurv⟩ := M.exists_survival_bound
  let : NeZero N := ⟨hN.ne'⟩
  have hblock (k : ℕ) : M.survival (k * N) ≤ fun t => r ^ k := by
    induction k with
    | zero => simp [survival]; rfl
    | succ k ih =>
      rw [Nat.succ_mul, survival, Function.iterate_add_apply]
      calc
        _ ≤ M.advance^[k * N] (fun _ => r) :=
          (M.advance_mono.iterate _ : Monotone (M.advance^[k * N])) hsurv
        _ = (fun t => r * M.survival (k * N) t) := by
          simpa only [Pi.one_apply, mul_one, survival] using M.iterate_advance_mul (k * N) r 1
        _ ≤ fun _ => r ^ (k + 1) := fun t => by
          rw [pow_succ']
          exact mul_le_mul_right (ih t) _
  calc
    (∑' n, M.survival n s) = ∑' p : ℕ × Fin N, M.survival (p.1 * N + p.2.val) s :=
      ((Nat.divModEquiv N).symm.tsum_eq (fun n => M.survival n s)).symm
    _ ≤ ∑' p : ℕ × Fin N, r ^ p.1 := tsum_le_tsum fun p =>
      (M.survival_antitone s (Nat.le_add_right _ _)).trans (hblock p.1 s)
    _ = (N : ℝ≥0∞) * ∑' k : ℕ, r ^ k := by
      rw [tsum_prod', ← ENNReal.tsum_mul_left]
      simp [tsum_fintype, nsmul_eq_mul]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (tsum_geometric_lt_top.mpr hr)

private theorem sum_length_pathMass (f : S → ℝ≥0∞) (n : ℕ) (s : S) :
    (∑ w : Fin n → α, pathMass (fun i a j => M.row i (some (a, j))) f (List.ofFn w) s) =
      (M.advance^[n] f) s := by
  induction n generalizing s with
  | zero => simp [pathMass]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => α)
    rw [← e.sum_comp, Fintype.sum_prod_type, Function.iterate_succ_apply', advance]
    simp only [e, Fin.consEquiv_apply, List.ofFn_cons, pathMass, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih]

private theorem tsum_length_stopMass_lt_top (s : S) :
    (∑' n : ℕ, (n : ℝ≥0∞) * M.stopMass n s) < ⊤ := by
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, (i : ℝ≥0∞) * M.stopMass i s) + (n : ℝ≥0∞) * M.survival n s =
        ∑ i ∈ Finset.range n, M.survival (i + 1) s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul, ← ih]
      rw [← M.stopMass_add_survival n, Pi.add_apply, mul_add]
      ac_rfl
  refine lt_of_le_of_lt ?_ (M.tsum_survival_lt_top s)
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  calc
    _ ≤ _ := le_self_add (b := (n : ℝ≥0∞) * M.survival n s)
    _ = _ := hsum n
    _ ≤ ∑ i ∈ Finset.range n, M.survival i s :=
      Finset.sum_le_sum fun i _ => M.survival_antitone s (Nat.le_succ i)
    _ ≤ _ := sum_le_tsum _

variable [MeasurableSpace (List α)] [MeasurableSingletonClass (List α)]

private theorem expectedLength_ne_top : M.expectedLength ≠ ⊤ := by
  classical
  rw [expectedLength, lintegral_countable']
  simp only [wordLaw_singleton, wordMass]
  cases M.initial with
  | none =>
    have hzero (w : List α) : (w.length : ℝ≥0∞) * (if w = [] then 1 else 0) = 0 := by
      by_cases hw : w = [] <;> simp [hw]
    simp [hzero]
  | some s =>
    refine ne_of_lt <| lt_of_eq_of_lt ?_ (M.tsum_length_stopMass_lt_top s)
    rw [← List.equivSigmaTuple.symm.tsum_eq, tsum_sigma']
    congr 1 with n
    simp only [List.equivSigmaTuple_symm_apply, List.length_ofFn, tsum_fintype, ← Finset.mul_sum,
      sum_length_pathMass, stopMass]

private theorem ae_wordMass_pos : ∀ᵐ w ∂M.wordLaw, 0 < M.wordMass w := by
  classical
  have hm : MeasurableSet {w | ¬ 0 < M.wordMass w} := (Set.to_countable _).measurableSet
  rw [ae_iff, wordLaw, Measure.sum_apply _ hm]
  refine tsum_eq_zero_iff.mpr fun w => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm]
  by_cases h : M.wordMass w = 0 <;> simp [pos_iff_ne_zero, h]

private theorem signedMean_length_mul (c : ℝ) :
    signedMean M.wordLaw (fun w => (((w.length : ℝ) * c : ℝ) : EReal)) =
      ((M.expectedLength.toReal * c : ℝ) : EReal) := by
  have part (d : ℝ) :
      ((∫⁻ w, ENNReal.ofReal ((w.length : ℝ) * d) ∂M.wordLaw) : EReal) =
        ((M.expectedLength.toReal * max d 0 : ℝ) : EReal) := by
    simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [lintegral_mul_const _ (measurable_of_countable _), ← expectedLength,
      ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top M.expectedLength_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  simp only [signedMean, ← EReal.coe_neg, ← mul_neg, EReal.real_coe_toENNReal, part]
  rw [← EReal.coe_sub, ← mul_sub, max_zero_sub_max_neg_zero_eq_self]

end StoppingSource

private theorem pathSum_mem_Icc (A : WeightedNFA α Q) (lo hi : ℚ)
    (bounds : ∀ s a t (h : t ∈ A.step s a), A.weight s a t h ∈ Set.Icc lo hi)
    {s t : Q} {w : List α} (p : A.toNFA.Path s t w) :
    (A.pathSum p : ℝ) ∈ Set.Icc ((w.length : ℝ) * lo) ((w.length : ℝ) * hi) := by
  induction p with
  | nil s => simp
  | cons t s u a w h p ih =>
    obtain ⟨hlo, hhi⟩ := bounds s a t h
    simp only [WeightedNFA.pathSum_cons, Rat.cast_add, List.length_cons, Nat.cast_succ,
      add_comm (w.length : ℝ) 1, add_mul, one_mul]
    exact ⟨add_le_add (by exact_mod_cast hlo) ih.1, add_le_add (by exact_mod_cast hhi) ih.2⟩

section FiniteWords
variable [MeasurableSpace (List α)] [MeasurableSingletonClass (List α)]

/-- Remark 1: when every positive-mass word has an accepting path, the expected sum is
between the expected length times any two bounds on the enabled transition weights.
Taking the minimum and maximum gives the extreme-weight version for a nonempty edge set. -/
public theorem sum_expectation_mem_Icc (A : WeightedNFA α Q) (M : StoppingSource α S)
    (lo hi : ℚ) (bounds : ∀ s a t (h : t ∈ A.step s a), A.weight s a t h ∈ Set.Icc lo hi)
    (accepts : ∀ w, 0 < M.wordMass w → w ∈ A.toNFA.accepts) :
    signedMean M.wordLaw A.sumValue ∈
      Set.Icc ((M.expectedLength.toReal * (lo : ℝ) : ℝ) : EReal)
        ((M.expectedLength.toReal * (hi : ℝ) : ℝ) : EReal) := by
  constructor
  · rw [← M.signedMean_length_mul]
    apply signedMean_mono_ae
    exact Filter.Eventually.of_forall fun w => le_iInf fun r =>
      EReal.coe_le_coe_iff.mpr (pathSum_mem_Icc A lo hi bounds r.path).1
  · rw [← M.signedMean_length_mul]
    apply signedMean_mono_ae
    filter_upwards [M.ae_wordMass_pos] with w hw
    obtain ⟨t, ht, hreach⟩ := NFA.mem_accepts.mp (accepts w hw)
    obtain ⟨s, hs, hst⟩ := NFA.mem_evalFrom_iff_exists.mp hreach
    obtain ⟨p⟩ := NFA.mem_evalFrom_iff_nonempty_path.mp hst
    exact (iInf_le _ (⟨s, t, hs, ht, p⟩ : A.FiniteRun w)).trans
      (EReal.coe_le_coe_iff.mpr (pathSum_mem_Icc A lo hi bounds p).2)

end FiniteWords

end Cslib.Automata.WordProbability

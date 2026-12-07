/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly
public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Tests for sequence assembly from corrupted shotgun reads

Concrete outcomes checked against the definitions: the sequence `011` over `Fin 2` with one
read of length `2` starting at position `1` (the read `11`); coverage of a sequence of length
`3` by reads of length `2`; the coverage probabilities of a sequence of length `2` by reads of
length `1` (`0`, `1/2` and `3/4` for one, two and three reads) and the coverage numbers `2` and
`3` for `δ = 1/2` and `δ = 1/4`; uniform probabilities on the outcomes of a sequence of length
`1` over `Bool`; admissible corruptions with `ε L` against `ε n`; the received multiset; success
and failure of reconstruction on an outcome; the empty output as an approximate reconstruction
algorithm for `C ε = 1` but not for `C ε = 1/2`; and the read length `⌊ln 8⌋₊ = 2`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.CorruptedReadAssembly

open Domains.Biology.ComputationalBiology.CorruptedReadAssembly Cslib.Algorithms.Lean Filter

/-! ### Sequences and reads -/

example : sequenceOf ((![0, 1, 1], ![1]) : Outcome (Fin 2) 3 2 1) = [0, 1, 1] := rfl

example : sequenceOf ((![0, 1, 1], ![1]) : Outcome (Fin 2) 3 2 1) ≠ [1, 1, 0] := by decide

example : read ((![0, 1, 1], ![1]) : Outcome (Fin 2) 3 2 1) 0 = [1, 1] := by decide

example : read ((![0, 1, 1], ![0]) : Outcome (Fin 2) 3 2 1) 0 = [0, 1] := by decide

example : read ((![0, 1, 1], ![1]) : Outcome (Fin 2) 3 2 1) 0 ≠ [0, 1] := by decide

/-! ### Coverage -/

example : Covers (n := 3) 2 (![0, 1] : Fin 2 → Fin (3 - 2 + 1)) := by decide

example : ¬ Covers (n := 3) 2 (![0, 0] : Fin 2 → Fin (3 - 2 + 1)) := by decide

example : ¬ Covers (n := 2) 1 (![1] : Fin 1 → Fin (2 - 1 + 1)) := by decide

example : coverProb 2 1 1 = 0 := by
  rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
  rw [show (Finset.univ.filter fun T : Fin 1 → Fin (2 - 1 + 1) => Covers (n := 2) 1 T).card = 0
    by decide]
  norm_num

example : coverProb 2 1 2 = 1 / 2 := by
  rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
  rw [show (Finset.univ.filter fun T : Fin 2 → Fin (2 - 1 + 1) => Covers (n := 2) 1 T).card = 2
    by decide]
  norm_num

example : coverProb 2 1 3 = 3 / 4 := by
  rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
  rw [show (Finset.univ.filter fun T : Fin 3 → Fin (2 - 1 + 1) => Covers (n := 2) 1 T).card = 6
    by decide]
  norm_num

/-- **Coverage numbers of a sequence of length two.** Reads of length `1` cover a sequence of
length `2` with probability `0` for at most one read, `1/2` for two reads and `3/4` for three
reads, so `coverageNumber 2 1 (1/2) = 2` and `coverageNumber 2 1 (1/4) = 3`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 3 (the definition of `N_cov (n, L, δ)`). -/
theorem coverageNumber_two_one :
    coverageNumber 2 1 (1 / 2) = 2 ∧ coverageNumber 2 1 (1 / 4) = 3 := by
  have p0 : coverProb 2 1 0 = 0 := by
    rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
    rw [show (Finset.univ.filter fun T : Fin 0 → Fin (2 - 1 + 1) => Covers (n := 2) 1 T).card =
      0 by decide]
    norm_num
  have p1 : coverProb 2 1 1 = 0 := by
    rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
    rw [show (Finset.univ.filter fun T : Fin 1 → Fin (2 - 1 + 1) => Covers (n := 2) 1 T).card =
      0 by decide]
    norm_num
  have p2 : coverProb 2 1 2 = 1 / 2 := by
    rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
    rw [show (Finset.univ.filter fun T : Fin 2 → Fin (2 - 1 + 1) => Covers (n := 2) 1 T).card =
      2 by decide]
    norm_num
  have p3 : coverProb 2 1 3 = 3 / 4 := by
    rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
    rw [show (Finset.univ.filter fun T : Fin 3 → Fin (2 - 1 + 1) => Covers (n := 2) 1 T).card =
      6 by decide]
    norm_num
  constructor
  · unfold coverageNumber
    refine le_antisymm (Nat.sInf_le (by simp only [Set.mem_ofPred_eq, p2]; norm_num))
      (le_csInf ⟨2, by simp only [Set.mem_ofPred_eq, p2]; norm_num⟩ fun k hk => ?_)
    rcases k with _ | _ | k
    · simp only [Set.mem_ofPred_eq, p0] at hk; norm_num at hk
    · simp only [Set.mem_ofPred_eq, p1] at hk; norm_num at hk
    · omega
  · unfold coverageNumber
    refine le_antisymm (Nat.sInf_le (by simp only [Set.mem_ofPred_eq, p3]; norm_num))
      (le_csInf ⟨3, by simp only [Set.mem_ofPred_eq, p3]; norm_num⟩ fun k hk => ?_)
    rcases k with _ | _ | _ | k
    · simp only [Set.mem_ofPred_eq, p0] at hk; norm_num at hk
    · simp only [Set.mem_ofPred_eq, p1] at hk; norm_num at hk
    · simp only [Set.mem_ofPred_eq, p2] at hk; norm_num at hk
    · omega

example : coverageNumber 3 2 (1 / 2) = 2 := by
  have p0 : coverProb 3 2 0 = 0 := by
    rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
    rw [show (Finset.univ.filter fun T : Fin 0 → Fin (3 - 2 + 1) =>
      Covers (n := 3) 2 T).card = 0 by decide]
    norm_num
  have p1 : coverProb 3 2 1 = 0 := by
    rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
    rw [show (Finset.univ.filter fun T : Fin 1 → Fin (3 - 2 + 1) =>
      Covers (n := 3) 2 T).card = 0 by decide]
    norm_num
  have p2 : coverProb 3 2 2 = 1 / 2 := by
    rw [coverProb, Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount]
    rw [show (Finset.univ.filter fun T : Fin 2 → Fin (3 - 2 + 1) =>
      Covers (n := 3) 2 T).card = 2 by decide]
    norm_num
  unfold coverageNumber
  refine le_antisymm (Nat.sInf_le (by simp only [Set.mem_ofPred_eq, p2]; norm_num))
    (le_csInf ⟨2, by simp only [Set.mem_ofPred_eq, p2]; norm_num⟩ fun k hk => ?_)
  rcases k with _ | _ | k
  · simp only [Set.mem_ofPred_eq, p0] at hk; norm_num at hk
  · simp only [Set.mem_ofPred_eq, p1] at hk; norm_num at hk
  · omega

/-! ### Uniform probabilities -/

example : prob {ω : Outcome Bool 1 1 1 | ω.1 0 = true} = 1 / 2 := by
  rw [prob, Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  rw [show (Finset.univ.filter fun ω : Outcome Bool 1 1 1 => ω ∈ {ω : Outcome Bool 1 1 1 |
    ω.1 0 = true}).card = 1 by decide]
  rw [show Fintype.card (Outcome Bool 1 1 1) = 2 by decide]
  norm_num

example : prob {ω : Outcome Bool 1 1 1 | ω.1 0 = true} ≠ 1 := by
  rw [prob, Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  rw [show (Finset.univ.filter fun ω : Outcome Bool 1 1 1 => ω ∈ {ω : Outcome Bool 1 1 1 |
    ω.1 0 = true}).card = 1 by decide]
  rw [show Fintype.card (Outcome Bool 1 1 1) = 2 by decide]
  norm_num

example : prob (Set.univ : Set (Outcome Bool 2 1 2)) = 1 := by
  rw [prob, Nat.card_univ, Nat.card_eq_fintype_card,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-! ### Corruptions and the received reads -/

private theorem editDistance_one_one_one_zero :
    (editDistance ([1, 1] : List (Fin 2)) [1, 0]).ret.distance = 1 := by
  refine le_antisymm (le_of_le_of_eq (editDistance_minimal _ _ [.keep 1, .substitute 1 0]
    (by simp [EditScript.Transforms, EditScript.apply?])) rfl) ?_
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  exact absurd ((editDistance_eq_zero_iff _ _).1 h) (by decide)

example : IsCorruption (1 / 2) ((![0, 1, 1], ![1]) : Outcome (Fin 2) 3 2 1) ![[1, 0]] := by
  intro i
  fin_cases i
  have hr : read ((![0, 1, 1], ![1]) : Outcome (Fin 2) 3 2 1) 0 = [1, 1] := by decide
  simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one, hr, editDistance_one_one_one_zero]
  norm_num

/-- `ε L = 4/5 < 1`, although `ε n = 6/5 ≥ 1`. -/
example : ¬ IsCorruption (2 / 5) ((![0, 1, 1], ![1]) : Outcome (Fin 2) 3 2 1) ![[1, 0]] := by
  intro h
  have h0 := h 0
  have hr : read ((![0, 1, 1], ![1]) : Outcome (Fin 2) 3 2 1) 0 = [1, 1] := by decide
  simp only [Matrix.cons_val_fin_one, hr, editDistance_one_one_one_zero] at h0
  norm_num at h0

example :
    ¬ IsCorruption 0 ((![0, 1, 1], ![0, 1]) : Outcome (Fin 2) 3 2 2) ![[0, 1], [0, 0]] := by
  intro h
  have h1 := h 1
  have hr : read ((![0, 1, 1], ![0, 1]) : Outcome (Fin 2) 3 2 2) 1 = [1, 1] := by decide
  have hne : (editDistance ([1, 1] : List (Fin 2)) [0, 0]).ret.distance ≠ 0 :=
    fun h0 => absurd ((editDistance_eq_zero_iff _ _).1 h0) (by decide)
  simp only [hr, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul] at h1
  exact hne (by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _))

example : received (![[0], [1], [0]] : Fin 3 → List (Fin 2)) = {[0], [0], [1]} := by decide

example : received (![[0], [1], [0]] : Fin 3 → List (Fin 2)) ≠ {[0], [1]} := by decide

/-! ### Success of a reconstruction -/

/-- **Exact reconstruction from an uncorrupted read.** For the sequence `true` of length `1`
read once with `ε = 0`, the algorithm that outputs `[true]` when the received multiset contains
it, and `[false]` otherwise, succeeds with approximation factor `1`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (with `ε = 0` approximate reconstruction is exact
reconstruction). -/
theorem succeeds_exact :
    Succeeds 0 1 (fun M => if [true] ∈ M then [true] else [false])
      ((![true], ![0]) : Outcome Bool 1 1 1) := by
  intro R hR
  have h0 := hR 0
  have hr : read ((![true], ![0]) : Outcome Bool 1 1 1) 0 = [true] := by decide
  rw [hr, zero_mul] at h0
  have he : R 0 = [true] :=
    ((editDistance_eq_zero_iff _ _).1 (Nat.eq_zero_of_le_zero (by exact_mod_cast h0))).symm
  have hR' : R = ![[true]] := by
    funext i
    fin_cases i
    exact he
  subst hR'
  have hm : [true] ∈ received (![[true]] : Fin 1 → List Bool) := by decide
  simp only [hm, ↓reduceIte]
  rw [show sequenceOf ((![true], ![0]) : Outcome Bool 1 1 1) = [true] by decide, editDistance_self]
  norm_num

example : ¬ Succeeds 0 1 (fun _ => [false]) ((![true], ![0]) : Outcome Bool 1 1 1) := by
  intro h
  have hc : IsCorruption 0 ((![true], ![0]) : Outcome Bool 1 1 1) ![[true]] := by
    intro i
    fin_cases i
    have hr : read ((![true], ![0]) : Outcome Bool 1 1 1) 0 = [true] := by decide
    simp [hr, editDistance_self]
  have h1 := h _ hc
  rw [show sequenceOf ((![true], ![0]) : Outcome Bool 1 1 1) = [true] by decide] at h1
  have hne : (editDistance [true] [false]).ret.distance ≠ 0 :=
    fun h => absurd ((editDistance_eq_zero_iff _ _).1 h) (by decide)
  have hpos : (1 : ℝ) ≤ (editDistance [true] [false]).ret.distance := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  norm_num at h1
  exact hne h1

example : Succeeds 1 1 (fun _ => []) ((![true], ![0]) : Outcome Bool 1 1 1) := by
  intro R _
  have hs : sequenceOf ((![true], ![0]) : Outcome Bool 1 1 1) = [true] := by decide
  rw [editDistance_nil_right, hs]
  norm_num

/-- **An adversarial corruption defeats a reconstruction.** For the sequence `true` of length `1`
read once with `ε = 1` and approximation factor `0`, the algorithm that outputs `[true]` when the
received multiset contains it, and `[false]` otherwise, does not succeed: the admissible
corruption `[false]` of the read `[true]` makes it output `[false]`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the corrupted reads `R̃_i` are arbitrary up to (1)). -/
theorem not_succeeds_adversarial :
    ¬ Succeeds 1 0 (fun M => if [true] ∈ M then [true] else [false])
      ((![true], ![0]) : Outcome Bool 1 1 1) := by
  intro h
  have hd : (editDistance [true] [false]).ret.distance = 1 := by
    refine le_antisymm (le_of_le_of_eq
      (editDistance_minimal _ _ [.substitute true false]
        (by simp [EditScript.Transforms, EditScript.apply?])) rfl) ?_
    exact Nat.one_le_iff_ne_zero.2 fun h =>
      absurd ((editDistance_eq_zero_iff _ _).1 h) (by decide)
  have hc : IsCorruption 1 ((![true], ![0]) : Outcome Bool 1 1 1) ![[false]] := by
    intro i
    fin_cases i
    have hr : read ((![true], ![0]) : Outcome Bool 1 1 1) 0 = [true] := by decide
    simp [hr, hd]
  have h1 := h _ hc
  have hm : [true] ∉ received (![[false]] : Fin 1 → List Bool) := by decide
  have hs : sequenceOf ((![true], ![0]) : Outcome Bool 1 1 1) = [true] := by decide
  simp only [hm, ↓reduceIte, hs, hd] at h1
  norm_num at h1

/-! ### Approximate reconstruction algorithms -/

example : IsApproxReconstruction Bool (fun _ => 1) (fun _ => 1) 1 1 0 fun _ _ => [] := by
  refine Eventually.of_forall fun n => ?_
  have hS : {ω : Outcome Bool n 1 1 | Succeeds 1 1 (fun _ => []) ω} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω R _ => ?_
    rw [editDistance_nil_right,
      Domains.Biology.ComputationalBiology.CorruptedReadAssembly.sequenceOf,
      List.length_ofFn]
    norm_num
  rw [hS, prob, Nat.card_univ, Nat.card_eq_fintype_card,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  norm_num

/-- **The empty output fails for `C ε = 1/2`.** With one read of length `1`, error rate `1` and
approximation factor `1/2`, the algorithm that always outputs the empty word is not an
approximate reconstruction algorithm with failure probability `1/2`: for `n ≥ 1` it fails on
every outcome.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the remark after (2) that `ed (X, ∅) = n`). -/
theorem not_isApproxReconstruction_nil :
    ¬ IsApproxReconstruction Bool (fun _ => 1) (fun _ => 1) 1 (1 / 2) (1 / 2) fun _ _ => [] := by
  intro h
  obtain ⟨n, hp, hn⟩ := (h.and (eventually_ge_atTop 1)).exists
  have hS : {ω : Outcome Bool n 1 1 | Succeeds 1 (1 / 2) (fun _ => []) ω} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have hc : IsCorruption 1 ω fun i => read ω i := fun i => by simp [editDistance_self]
    have h1 := hω _ hc
    rw [editDistance_nil_right,
      Domains.Biology.ComputationalBiology.CorruptedReadAssembly.sequenceOf,
      List.length_ofFn] at h1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hS, prob, Nat.card_eq_fintype_card] at hp
  simp at hp
  linarith

/-- With failure probability `δ = 1` every algorithm qualifies, since `1 - δ = 0`. -/
example : IsApproxReconstruction Bool (fun _ => 1) (fun _ => 1) 1 (1 / 2) 1 fun _ _ => [] :=
  Eventually.of_forall fun _ => by
    rw [sub_self, prob]
    positivity

example : IsApproxReconstruction Bool (fun _ => 2) (fun _ => 3) (1 / 4) 4 0
    fun n M => if M.card = 3 ∧ ∀ w ∈ M, w.length = 2 then []
      else List.replicate (4 * n) true := by
  refine (eventually_ge_atTop 2).mono fun n hn => ?_
  have hS : {ω : Outcome Bool n 2 3 | Succeeds (1 / 4) 4 (fun M =>
      if M.card = 3 ∧ ∀ w ∈ M, w.length = 2 then [] else List.replicate (4 * n) true) ω} =
        Set.univ := by
    refine Set.eq_univ_of_forall fun ω R hR => ?_
    have hRi : ∀ i, R i = read ω i := fun i => by
      have h := hR i
      have hlt : ((editDistance (read ω i) (R i)).ret.distance : ℝ) < 1 := by
        push_cast at h; linarith
      have h0 : (editDistance (read ω i) (R i)).ret.distance = 0 :=
        Nat.lt_one_iff.1 (by exact_mod_cast hlt)
      exact ((editDistance_eq_zero_iff _ _).1 h0).symm
    have hlen : ∀ i, (R i).length = 2 := fun i => by
      rw [hRi]
      simp only [Domains.Biology.ComputationalBiology.CorruptedReadAssembly.read, sequenceOf,
        List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_ofFn]
      have := (ω.2 i).isLt
      omega
    have hcard : (received R).card = 3 := by simp [received]
    have hall : ∀ w ∈ received R, w.length = 2 := by
      intro w hw
      simp only [received, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hw
      obtain ⟨i, rfl⟩ := hw
      exact hlen i
    beta_reduce
    split_ifs with hc
    · rw [editDistance_nil_right, sequenceOf, List.length_ofFn]
      norm_num
    · exact absurd ⟨hcard, hall⟩ hc
  rw [hS, prob, Nat.card_univ, Nat.card_eq_fintype_card,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  norm_num

/-- **Only large sequence lengths count.** The algorithm that outputs `[true]` for sequences of
length `0` and the empty word otherwise is an approximate reconstruction algorithm for error rate
`1` with approximation factor `1` and failure probability `0`, although it fails for `n = 0`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the goal (2) is required for all `n` large enough). -/
theorem isApproxReconstruction_eventually :
    IsApproxReconstruction Bool (fun _ => 1) (fun _ => 1) 1 1 0
      fun n _ => if n = 0 then [true] else [] := by
  refine (eventually_ge_atTop 1).mono fun n hn => ?_
  have hS : {ω : Outcome Bool n 1 1 |
      Succeeds 1 1 (fun _ => if n = 0 then [true] else []) ω} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω R _ => ?_
    simp only [show ¬ n = 0 by omega, ↓reduceIte]
    rw [editDistance_nil_right,
      Domains.Biology.ComputationalBiology.CorruptedReadAssembly.sequenceOf, List.length_ofFn]
    norm_num
  rw [hS, prob, Nat.card_univ, Nat.card_eq_fintype_card,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  norm_num

/-- **Success for infinitely many lengths is not enough.** The algorithm that outputs the empty
word for even `n` and `3 n` letters `true` for odd `n` is not an approximate reconstruction
algorithm for error rate `1` with approximation factor `1` and failure probability `0`: for odd
`n` its output is at edit distance at least `2 n > n` from every sequence of length `n`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the goal (2) is required for all `n` large enough). -/
theorem not_isApproxReconstruction_odd :
    ¬ IsApproxReconstruction Bool (fun _ => 1) (fun _ => 1) 1 1 0
      fun n _ => if Even n then [] else List.replicate (3 * n) true := by
  intro h
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  have hp := hM (2 * M + 1) (by omega)
  have hodd : ¬ Even (2 * M + 1) := by
    rw [Nat.not_even_iff_odd]
    exact odd_two_mul_add_one M
  have hS : {ω : Outcome Bool (2 * M + 1) 1 1 | Succeeds 1 1
      (fun _ => if Even (2 * M + 1) then [] else List.replicate (3 * (2 * M + 1)) true) ω} =
        ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have hc : IsCorruption 1 ω fun i => read ω i := fun i => by simp [editDistance_self]
    have h1 := hω _ hc
    simp only [hodd, ↓reduceIte] at h1
    have h2 := length_le_length_add_editDistance
      (Domains.Biology.ComputationalBiology.CorruptedReadAssembly.sequenceOf ω)
      (List.replicate (3 * (2 * M + 1)) true)
    rw [List.length_replicate,
      Domains.Biology.ComputationalBiology.CorruptedReadAssembly.sequenceOf,
      List.length_ofFn] at h2
    rw [Domains.Biology.ComputationalBiology.CorruptedReadAssembly.sequenceOf] at h1
    have h3 : ((3 * (2 * M + 1) : ℕ) : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) +
        ((editDistance (List.ofFn ω.1)
          (List.replicate (3 * (2 * M + 1)) true)).ret.distance : ℝ) := by
      exact_mod_cast h2
    push_cast at h1 h3
    linarith
  rw [hS, prob, Nat.card_eq_fintype_card] at hp
  simp at hp
  linarith

/-! ### Read lengths -/

example : readLength 1 8 = 2 := by
  rw [readLength, one_mul, Nat.cast_ofNat, Nat.floor_eq_iff (Real.log_nonneg (by norm_num))]
  have h₁ : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h₂ : 2.7182818283 ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num), show ((2 : ℕ) : ℝ) = 2 by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    norm_num at h₁ ⊢
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num), show ((2 : ℕ) : ℝ) + 1 = ((3 : ℕ) : ℝ) * 1 by
      norm_num, Real.exp_nat_mul]
    norm_num at h₂ ⊢
    linarith

example : readLength 1 8 ≠ 3 := by
  rw [readLength, one_mul, Nat.cast_ofNat]
  intro h
  have hle := ((Nat.floor_eq_iff (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8))).1 h).1
  rw [Real.le_log_iff_exp_le (by norm_num), show ((3 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num,
    Real.exp_nat_mul] at hle
  have h₂ : 2.7182818283 ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  norm_num at h₂ hle
  linarith

example : readLength 0 8 = 0 := by
  simp [readLength]

end DomainsTest.Biology.ComputationalBiology.CorruptedReadAssembly

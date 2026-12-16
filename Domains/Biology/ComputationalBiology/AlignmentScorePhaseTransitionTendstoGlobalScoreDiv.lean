/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SequenceComparisonShared
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import MathlibExt.Probability.Concentration.McDiarmidPi
import MathlibExt.Probability.PairwiseIndepSLLN
import Mathlib.Analysis.Subadditive
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-!
# The growth constant for global alignment scores

`WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted.IsAlignment`,
`WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted.alignScore`,
`WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted.optScore`,
`WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted.window`,
`WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted.globalScore`, and
`WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted.growthConst`
define the alignment model and its candidate growth constant.

## Main results

`WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted.tendsto_globalScore_div`
proves convergence of the expected normalized score and almost-sure convergence of the normalized
score for i.i.d. letters from a countable alphabet with measurable singletons, a probability
measure, and finite nonnegative penalties. The proof uses superadditivity, Fekete's lemma,
bounded differences, and the Borel–Cantelli lemma.

Sources: R. Arratia and M. S. Waterman, "A phase transition for the score in matching random
sequences allowing deletions", Annals of Applied Probability 4 (1994) 200–225,
doi:10.1214/aoap/1177005208, p.201 and equation (6) (p.204).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)

section Score

variable {α : Type*}

/-- `P` is an **alignment** of words of lengths `a` and `b`: a set of index pairs `(i, j)` with
`i < a`, `j < b`, strictly increasing in both coordinates (any two distinct pairs are ordered the
same way in both). -/
def IsAlignment (a b : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ x ∈ P, x.1 < a ∧ x.2 < b) ∧
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (x.1 < y.1 ∧ x.2 < y.2) ∨ (y.1 < x.1 ∧ y.2 < x.2)

open Classical in
/-- The score of the alignment `P` of `I` and `J`: matched equal letters count `+1`, matched
unequal letters `-μ`, and each of the `|I| + |J| - 2 |P|` unmatched letters `-δ`. -/
noncomputable def alignScore (μ δ : ℝ) (I J : List α) (P : Finset (ℕ × ℕ)) : ℝ :=
  ((P.filter fun x => I[x.1]? = J[x.2]?).card : ℝ) -
    μ * (P.filter fun x => I[x.1]? ≠ J[x.2]?).card -
    δ * ((I.length + J.length : ℕ) - 2 * P.card : ℝ)

/-- **Optimal alignment score.** `S(I, J)`, the largest score of an alignment of `I` and `J` (a
finite, nonempty set of values; the empty alignment is allowed). `Cslib.Algorithms.Lean.nwScore`
is the integer-valued counterpart, over alignments written as column lists; here the penalties
`μ` and `δ` are real. -/
noncomputable def optScore (μ δ : ℝ) (I J : List α) : ℝ :=
  sSup (alignScore μ δ I J '' {P | IsAlignment I.length J.length P})

/-- The word `X_{i+1} … X_{i+len}`. -/
def window (X : ℕ → α) (i len : ℕ) : List α :=
  (List.range len).map fun k => X (i + 1 + k)

end Score

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The global score `S_t(ω) = S(A₁ … A_t, B₁ … B_t)`. -/
noncomputable def globalScore (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (t : ℕ) (ω : Ω) : ℝ :=
  optScore μ δ (window (fun i => Z (Sum.inl i) ω) 0 t) (window (fun j => Z (Sum.inr j) ω) 0 t)

/-- **Growth constant.** `a(μ, δ) = sup_{t ≥ 1} E S_t / t`, with `E` the Bochner integral: the
ordinary expectation of an integrable `S_t`, and `0` otherwise. -/
noncomputable def growthConst (P : Measure Ω) (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) : ℝ :=
  ⨆ t : ℕ, (∫ ω, globalScore μ δ Z (t + 1) ω ∂P) / (t + 1)

private lemma alignment_card_le (a b : ℕ) (A : Finset (ℕ × ℕ))
    (hA : IsAlignment a b A) : A.card ≤ a ∧ A.card ≤ b := by
  constructor
  · have h := Finset.card_le_card_of_injOn Prod.fst
      (s := A) (t := Finset.range a)
      (fun x hx => Finset.mem_range.mpr (hA.1 x hx).1)
      (fun x hx y hy hxy => by
        by_contra hne
        rcases hA.2 x hx y hy hne with h | h <;> omega)
    simpa using h
  · have h := Finset.card_le_card_of_injOn Prod.snd
      (s := A) (t := Finset.range b)
      (fun x hx => Finset.mem_range.mpr (hA.1 x hx).2)
      (fun x hx y hy hxy => by
        by_contra hne
        rcases hA.2 x hx y hy hne with h | h <;> omega)
    simpa using h

private lemma alignScore_le {β : Type*} (μ δ : ℝ) (I J : List β)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (A : Finset (ℕ × ℕ))
    (hA : IsAlignment I.length J.length A) : alignScore μ δ I J A ≤ I.length := by
  classical
  have hc := alignment_card_le I.length J.length A hA
  have hf := Finset.card_le_card (Finset.filter_subset (fun x => I[x.1]? = J[x.2]?) A)
  have hd : (0 : ℝ) ≤ (I.length + J.length : ℕ) - 2 * A.card := by
    have : 2 * A.card ≤ I.length + J.length := by omega
    exact sub_nonneg.mpr (by exact_mod_cast this)
  unfold alignScore
  have hm : (0 : ℝ) ≤ μ * (A.filter fun x => I[x.1]? ≠ J[x.2]?).card := by positivity
  have hdel : 0 ≤ δ * ((I.length + J.length : ℕ) - 2 * A.card : ℝ) := mul_nonneg hδ hd
  have hf' : ((A.filter fun x => I[x.1]? = J[x.2]?).card : ℝ) ≤ I.length := by
    exact_mod_cast hf.trans hc.1
  linarith

private lemma score_bddAbove {β : Type*} (μ δ : ℝ) (I J : List β)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    BddAbove (alignScore μ δ I J '' {A | IsAlignment I.length J.length A}) := by
  refine ⟨I.length, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact alignScore_le μ δ I J hμ hδ A hA

private lemma optScore_bounds {β : Type*} (μ δ : ℝ) (I J : List β)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    -δ * (I.length + J.length) ≤ optScore μ δ I J ∧ optScore μ δ I J ≤ I.length := by
  classical
  have he : IsAlignment I.length J.length ∅ := by simp [IsAlignment]
  constructor
  · have h := le_csSup (score_bddAbove μ δ I J hμ hδ) (Set.mem_image_of_mem _ he)
    simpa [alignScore, optScore] using h
  · exact csSup_le ⟨_, Set.mem_image_of_mem _ he⟩ (by
      rintro _ ⟨A, hA, rfl⟩
      exact alignScore_le μ δ I J hμ hδ A hA)

open Classical in
private lemma alignScore_sum {β : Type*} (μ δ : ℝ) (I J : List β)
    (A : Finset (ℕ × ℕ)) :
    alignScore μ δ I J A =
      (∑ x ∈ A, if I[x.1]? = J[x.2]? then (1 : ℝ) else -μ) -
        δ * ((I.length + J.length : ℕ) - 2 * A.card : ℝ) := by
  classical
  simp only [alignScore, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_neg]
  ring

private lemma alignment_append (a b c d : ℕ) (A B : Finset (ℕ × ℕ))
    (hA : IsAlignment a b A) (hB : IsAlignment c d B) :
    IsAlignment (a + c) (b + d) (A ∪ B.image (fun x => (a + x.1, b + x.2))) := by
  constructor
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have := hA.1 x hx
      omega
    · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have := hB.1 y hy
      dsimp
      omega
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hA.2 x hx y hy hne
    · rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      have := hA.1 x hx
      left
      dsimp
      omega
    · rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      have := hA.1 y hy
      right
      dsimp
      omega
    · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := by intro h; subst v; exact hne rfl
      rcases hB.2 u hu v hv huv with h | h
      · left
        dsimp
        omega
      · right
        dsimp
        omega

private lemma alignScore_append {β : Type*} (μ δ : ℝ) (I J I' J' : List β)
    (A B : Finset (ℕ × ℕ)) (hA : IsAlignment I.length J.length A) :
    alignScore μ δ (I ++ I') (J ++ J')
      (A ∪ B.image (fun x => (I.length + x.1, J.length + x.2))) =
        alignScore μ δ I J A + alignScore μ δ I' J' B := by
  classical
  let f : ℕ × ℕ → ℕ × ℕ := fun x => (I.length + x.1, J.length + x.2)
  have hf : Function.Injective f := by
    intro x y h
    apply Prod.ext <;> have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;>
      dsimp [f] at * <;> omega
  have hd : Disjoint A (B.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    rcases Finset.mem_image.mp hx' with ⟨y, hy, hxy⟩
    have := (hA.1 x hx).1
    have := congrArg Prod.fst hxy
    dsimp [f] at *
    omega
  have hleft : ∀ x ∈ A,
      (if (I ++ I')[x.1]? = (J ++ J')[x.2]? then (1 : ℝ) else -μ) =
        (if I[x.1]? = J[x.2]? then (1 : ℝ) else -μ) := by
    intro x hx
    have h := hA.1 x hx
    simp [List.getElem?_append, h.1, h.2]
  have hright : ∀ x ∈ B,
      (if (I ++ I')[(f x).1]? = (J ++ J')[(f x).2]? then (1 : ℝ) else -μ) =
        (if I'[x.1]? = J'[x.2]? then (1 : ℝ) else -μ) := by
    intro x hx
    simp [f, List.getElem?_append]
  change alignScore μ δ (I ++ I') (J ++ J') (A ∪ B.image f) = _
  simp only [alignScore_sum, Finset.sum_union hd, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective B hf, List.length_append, Nat.cast_add]
  rw [Finset.sum_congr rfl hleft, Finset.sum_image (fun x _ y _ h => hf h)]
  rw [Finset.sum_congr rfl hright]
  ring

private lemma optScore_append {β : Type*} (μ δ : ℝ) (I J I' J' : List β)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    optScore μ δ I J + optScore μ δ I' J' ≤ optScore μ δ (I ++ I') (J ++ J') := by
  classical
  have he (U V : List β) : (alignScore μ δ U V '' {A | IsAlignment U.length V.length A}).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (show IsAlignment U.length V.length ∅ by simp [IsAlignment])⟩
  have hpair (A B : Finset (ℕ × ℕ)) (hA : IsAlignment I.length J.length A)
      (hB : IsAlignment I'.length J'.length B) :
      alignScore μ δ I J A + alignScore μ δ I' J' B ≤
        optScore μ δ (I ++ I') (J ++ J') := by
    have hab : IsAlignment (I ++ I').length (J ++ J').length
        (A ∪ B.image (fun x => (I.length + x.1, J.length + x.2))) := by
      simpa only [List.length_append] using alignment_append _ _ _ _ A B hA hB
    have h := le_csSup (score_bddAbove μ δ (I ++ I') (J ++ J') hμ hδ)
      (Set.mem_image_of_mem _ hab)
    simpa only [optScore, alignScore_append μ δ I J I' J' A B hA] using h
  have hA (A : Finset (ℕ × ℕ)) (hA : IsAlignment I.length J.length A) :
      alignScore μ δ I J A + optScore μ δ I' J' ≤ optScore μ δ (I ++ I') (J ++ J') := by
    have h : optScore μ δ I' J' ≤
        optScore μ δ (I ++ I') (J ++ J') - alignScore μ δ I J A := by
      refine csSup_le (he I' J') ?_
      rintro _ ⟨B, hB, rfl⟩
      linarith [hpair A B hA hB]
    linarith
  have h : optScore μ δ I J ≤
      optScore μ δ (I ++ I') (J ++ J') - optScore μ δ I' J' := by
    refine csSup_le (he I J) ?_
    rintro _ ⟨A, h, rfl⟩
    linarith [hA A h]
  linarith

private lemma window_append {β : Type*} (X : ℕ → β) (i m n : ℕ) :
    window X i (m + n) = window X i m ++ window X (i + m) n := by
  simp only [window, List.range_add, List.map_append, List.map_map, Function.comp_def]
  congr 2
  funext k
  congr 1
  omega

private noncomputable def blockScore (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α)
    (i n : ℕ) (ω : Ω) : ℝ :=
  optScore μ δ (window (fun k => Z (Sum.inl k) ω) i n)
    (window (fun k => Z (Sum.inr k) ω) i n)

private noncomputable def sampleScore {β : Type*} (μ δ : ℝ) (n : ℕ)
    (x : Fin n ⊕ Fin n → β) : ℝ :=
  optScore μ δ (List.ofFn fun j => x (Sum.inl j)) (List.ofFn fun j => x (Sum.inr j))

private def sampleLetters (Z : ℕ ⊕ ℕ → Ω → α) (i n : ℕ) (ω : Ω) :
    Fin n ⊕ Fin n → α :=
  fun j => Z (Sum.map (fun k : Fin n => i + 1 + k) (fun k : Fin n => i + 1 + k) j) ω

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma blockScore_sample (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α)
    (i n : ℕ) (ω : Ω) : blockScore μ δ Z i n ω = sampleScore μ δ n (sampleLetters Z i n ω) := by
  unfold blockScore sampleScore sampleLetters
  congr 1 <;> apply List.ext_getElem (by simp [window]) <;>
    intro k hk hk' <;> simp [window]

private lemma sampleLetters_measurable (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (i n : ℕ) : Measurable (sampleLetters Z i n) := by
  refine measurable_pi_iff.mpr ?_
  intro j
  cases j with
  | inl k =>
    have h := hZ.measurable (Sum.inl (i + k))
    simpa [sampleLetters, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  | inr k =>
    have h := hZ.measurable (Sum.inr (i + k))
    simpa [sampleLetters, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

-- An injective choice of finitely many window positions always has this product law.
private abbrev letters (Z : ℕ ⊕ ℕ → Ω → α) {ι : Type*} (f : ι → ℕ ⊕ ℕ) (ω : Ω) (k : ι) :=
  Z (Sum.map Nat.succ Nat.succ (f k)) ω

private lemma selected_law {ι : Type*} [Fintype ι] (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (p : ι → ℕ ⊕ ℕ) (inj : Function.Injective p) :
    P.map (letters Z p) = Measure.pi (fun _ => P.map (Z (.inl 1))) := by
  refine ((hZ.indep.precomp inj).map_fun_eq_pi_map
    (fun x => (hZ.measurable (p x)).aemeasurable)).trans ?_
  congr 1; funext x; exact (hZ.identDistrib (p x)).map_eq

private lemma sampleLetters_law (P : Measure Ω)
    (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (i n : ℕ) :
    P.map (sampleLetters Z i n) = Measure.pi (fun _ : Fin n ⊕ Fin n => P.map (Z (Sum.inl 1))) := by
  let f : Fin n ⊕ Fin n → ℕ ⊕ ℕ :=
    Sum.map (fun k : Fin n => i + k) (fun k : Fin n => i + k)
  have hf : Function.Injective f := by
    apply Sum.map_injective.mpr
    constructor <;> intro x y h <;> apply Fin.ext <;> dsimp at h ⊢ <;> omega
  have heq : letters Z f = sampleLetters Z i n := by
    funext ω j
    cases j <;> simp [f, letters, sampleLetters, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rw [← heq]; exact selected_law P Z hZ f hf

private lemma blockScore_measurable [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ)
    (i n : ℕ) : Measurable (blockScore μ δ Z i n) := by
  have h := (measurable_of_countable (sampleScore (β := α) μ δ n)).comp
    (sampleLetters_measurable P Z hZ i n)
  simpa only [Function.comp_def, ← blockScore_sample] using h

private lemma blockScore_integrable [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (i n : ℕ) :
    Integrable (blockScore μ δ Z i n) P := by
  refine Integrable.of_bound (blockScore_measurable P Z hZ μ δ i n).aestronglyMeasurable
    ((1 + 2 * δ) * n) (Eventually.of_forall fun ω => ?_)
  have h := optScore_bounds μ δ (window (fun k => Z (Sum.inl k) ω) i n)
    (window (fun k => Z (Sum.inr k) ω) i n) hμ hδ
  simp only [window, List.length_map, List.length_range] at h
  rw [Real.norm_eq_abs, abs_le]
  change _ ≤ blockScore μ δ Z i n ω ∧ blockScore μ δ Z i n ω ≤ _
  dsimp only [blockScore, window]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdn := mul_nonneg hδ hn
  constructor <;> nlinarith

private lemma blockScore_integral_eq [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (μ δ : ℝ) (i n : ℕ) :
    (∫ ω, blockScore μ δ Z i n ω ∂P) = ∫ ω, globalScore μ δ Z n ω ∂P := by
  have h : IdentDistrib (sampleLetters Z i n) (sampleLetters Z 0 n) P P :=
    ⟨(sampleLetters_measurable P Z hZ i n).aemeasurable,
      (sampleLetters_measurable P Z hZ 0 n).aemeasurable,
      (sampleLetters_law P Z hZ i n).trans (sampleLetters_law P Z hZ 0 n).symm⟩
  have h' := (h.comp (measurable_of_countable (sampleScore (β := α) μ δ n))).integral_eq
  simpa only [Function.comp_def, ← blockScore_sample, blockScore, globalScore] using h'

private lemma expectedScore_superadditive [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (m n : ℕ) :
    (∫ ω, globalScore μ δ Z m ω ∂P) + (∫ ω, globalScore μ δ Z n ω ∂P) ≤
      ∫ ω, globalScore μ δ Z (m + n) ω ∂P := by
  have hi := blockScore_integrable P Z hZ μ δ hμ hδ
  have hpoint (ω : Ω) :
      blockScore μ δ Z 0 m ω + blockScore μ δ Z m n ω ≤ blockScore μ δ Z 0 (m + n) ω := by
    dsimp only [blockScore]
    rw [window_append, window_append, Nat.zero_add]
    exact optScore_append μ δ _ _ _ _ hμ hδ
  have h := integral_mono ((hi 0 m).add (hi m n)) (hi 0 (m + n)) hpoint
  change (∫ ω, blockScore μ δ Z 0 m ω + blockScore μ δ Z m n ω ∂P) ≤
    ∫ ω, blockScore μ δ Z 0 (m + n) ω ∂P at h
  rw [integral_add (hi 0 m) (hi m n), blockScore_integral_eq P Z hZ μ δ m n] at h
  exact h

private lemma expectedScore_le [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (n : ℕ) :
    (∫ ω, globalScore μ δ Z n ω ∂P) ≤ n := by
  have h := integral_mono (blockScore_integrable P Z hZ μ δ hμ hδ 0 n)
    (integrable_const (n : ℝ)) (fun ω => ?_)
  · simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, blockScore, globalScore]
      using h
  · exact (optScore_bounds μ δ _ _ hμ hδ).2.trans_eq (by simp [window])

open scoped Pointwise in
private lemma expectedScore_tendsto [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    Tendsto (fun n : ℕ => (∫ ω, globalScore μ δ Z n ω ∂P) / n) atTop
      (𝓝 (growthConst P μ δ Z)) := by
  let f : ℕ → ℝ := fun n => ∫ ω, globalScore μ δ Z n ω ∂P
  have hs : Subadditive (fun n => -f n) := by
    intro m n
    have h := expectedScore_superadditive P Z hZ μ δ hμ hδ m n
    dsimp only [f]
    linarith
  have hbound (n : ℕ) : f n ≤ n := expectedScore_le P Z hZ μ δ hμ hδ n
  have hbelow : BddBelow (Set.range fun n : ℕ => -f n / n) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      linarith [hbound n]
  have habove : BddAbove (Set.range fun n : ℕ => f (n + 1) / (n + 1)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
    simpa using hbound (n + 1)
  have heq : (fun n : ℕ => -f n / n) '' Set.Ici 1 =
      -(Set.range fun n : ℕ => f (n + 1) / (n + 1)) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_neg, Set.mem_range, neg_div]
    constructor
    · rintro ⟨n, hn, hx⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact ⟨k, by simpa using congrArg Neg.neg hx⟩
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by omega, by simpa using congrArg Neg.neg hn⟩
  have hlim : hs.lim = -growthConst P μ δ Z := by
    rw [Subadditive.lim, heq, csInf_neg (Set.range_nonempty _) habove]
    rfl
  have h := (hs.tendsto_lim hbelow).neg
  simpa only [hlim, neg_div, neg_neg] using h

private lemma sampleAlignment_change {β : Type*} (μ δ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (x : Fin n ⊕ Fin n → β) (i : Fin n ⊕ Fin n) (y : β) (A : Finset (ℕ × ℕ))
    (hA : IsAlignment n n A) :
    |alignScore μ δ (List.ofFn fun j => Function.update x i y (Sum.inl j))
        (List.ofFn fun j => Function.update x i y (Sum.inr j)) A -
      alignScore μ δ (List.ofFn fun j => x (Sum.inl j))
        (List.ofFn fun j => x (Sum.inr j)) A| ≤ 1 + μ := by
  classical
  let r (z : Fin n ⊕ Fin n → β) (p : ℕ × ℕ) : ℝ :=
    if (List.ofFn fun j => z (Sum.inl j))[p.1]? =
      (List.ofFn fun j => z (Sum.inr j))[p.2]? then 1 else -μ
  let coord : ℕ × ℕ → ℕ := match i with | .inl _ => Prod.fst | .inr _ => Prod.snd
  let k : ℕ := i.elim Fin.val Fin.val
  have hc : (A.filter fun p => coord p = k).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro p hp q hq
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    by_contra hne
    have h := hA.2 p hp'.1 q hq'.1 hne
    cases i <;> dsimp [coord, k] at * <;> rcases h with h | h <;> omega
  have hr (p : ℕ × ℕ) : |r (Function.update x i y) p - r x p| ≤ 1 + μ := by
    dsimp only [r]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  have hsame (p : ℕ × ℕ) (hp : p ∈ A) (hne : coord p ≠ k) :
      r (Function.update x i y) p = r x p := by
    have hb := hA.1 p hp
    cases i <;> dsimp [coord, k] at hne <;>
      simp [r, List.getElem?_ofFn, hb.1, hb.2, Fin.ext_iff, hne]
  have hsum : |(∑ p ∈ A, r (Function.update x i y) p) - ∑ p ∈ A, r x p| ≤ 1 + μ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ p ∈ A, (r (Function.update x i y) p - r x p)| ≤
          ∑ p ∈ A, |r (Function.update x i y) p - r x p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ A, if coord p = k then 1 + μ else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases h : coord p = k
        · simpa only [ite_eq_left h] using hr p
        · simp only [ite_eq_right h, hsame p hp h, sub_self, abs_zero, le_refl]
      _ = (A.filter fun p => coord p = k).card * (1 + μ) := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 + μ := by
        have hc' : ((A.filter fun p => coord p = k).card : ℝ) ≤ 1 := by exact_mod_cast hc
        nlinarith
  have heq : alignScore μ δ (List.ofFn fun j => Function.update x i y (Sum.inl j))
        (List.ofFn fun j => Function.update x i y (Sum.inr j)) A -
      alignScore μ δ (List.ofFn fun j => x (Sum.inl j))
        (List.ofFn fun j => x (Sum.inr j)) A =
      (∑ p ∈ A, r (Function.update x i y) p) - ∑ p ∈ A, r x p := by
    simp only [alignScore_sum, List.length_ofFn]
    dsimp only [r]
    ring
  rwa [heq]

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma sampleScore_change
    (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (n : ℕ)
    (x : Fin n ⊕ Fin n → α) (i : Fin n ⊕ Fin n) (y : α) :
    |sampleScore μ δ n (Function.update x i y) - sampleScore μ δ n x| ≤ 1 + μ := by
  classical
  let U := List.ofFn fun j => Function.update x i y (Sum.inl j)
  let V := List.ofFn fun j => Function.update x i y (Sum.inr j)
  let I := List.ofFn fun j => x (Sum.inl j)
  let J := List.ofFn fun j => x (Sum.inr j)
  have he (L K : List α) : (alignScore μ δ L K '' {A | IsAlignment L.length K.length A}).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (show IsAlignment L.length K.length ∅ by simp [IsAlignment])⟩
  have hdiff (A : Finset (ℕ × ℕ)) (hA : IsAlignment n n A) :
      |alignScore μ δ U V A - alignScore μ δ I J A| ≤ 1 + μ :=
    sampleAlignment_change μ δ hμ n x i y A hA
  have hupper : optScore μ δ U V ≤ optScore μ δ I J + (1 + μ) := by
    apply csSup_le (he U V)
    rintro _ ⟨A, hA, rfl⟩
    have hA' : IsAlignment n n A := by simpa [U, V] using hA
    have hl := le_csSup (score_bddAbove μ δ I J hμ hδ)
      (Set.mem_image_of_mem _ (show IsAlignment I.length J.length A by simpa [I, J] using hA'))
    have hd := (abs_le.mp (hdiff A hA')).2
    change alignScore μ δ I J A ≤ optScore μ δ I J at hl
    linarith
  have hlower : optScore μ δ I J ≤ optScore μ δ U V + (1 + μ) := by
    apply csSup_le (he I J)
    rintro _ ⟨A, hA, rfl⟩
    have hA' : IsAlignment n n A := by simpa [I, J] using hA
    have hl := le_csSup (score_bddAbove μ δ U V hμ hδ)
      (Set.mem_image_of_mem _ (show IsAlignment U.length V.length A by simpa [U, V] using hA'))
    have hd := (abs_le.mp (hdiff A hA')).1
    change alignScore μ δ U V A ≤ optScore μ δ U V at hl
    linarith
  change |optScore μ δ U V - optScore μ δ I J| ≤ 1 + μ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped NNReal in
private lemma globalScore_subgaussian [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (n : ℕ) :
    HasSubgaussianMGF (fun ω => globalScore μ δ Z n ω - ∫ η, globalScore μ δ Z n η ∂P)
      ((n + n : ℝ≥0) * (1 + μ).toNNReal ^ 2 / 4) P := by
  classical
  let ν := P.map (Z (Sum.inl 1))
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (Z (Sum.inl 1)) P from
      (hZ.measurable (Sum.inl 0)).aemeasurable)).mpr inferInstance
  let e : Fin (Fintype.card (Fin n ⊕ Fin n)) ≃ (Fin n ⊕ Fin n) := (Fintype.equivFin _).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => α) e
  have hE := measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin n => ν) e
  let C : ℝ≥0 := (1 + μ).toNNReal
  have hupdate (x : Fin (Fintype.card (Fin n ⊕ Fin n)) → α) (i) (y : α) :
      E (Function.update x i y) = Function.update (E x) (e i) y := by
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    simp [E, MeasurableEquiv.piCongrLeft_apply_apply, Function.update_apply, e.injective.eq_iff]
  have h := hasSubgaussianMGF_sub_integral_of_bounded_differences
    (μ := fun _ : Fin (Fintype.card (Fin n ⊕ Fin n)) => ν)
    (c := fun _ => C) ((measurable_of_countable (sampleScore (β := α) μ δ n)).comp E.measurable)
    (fun x i y => by
      dsimp only [Function.comp_def]
      rw [hupdate]
      simpa only [C, Real.coe_toNNReal (1 + μ) (by linarith : 0 ≤ 1 + μ)] using
        sampleScore_change μ δ hμ hδ n (E x) (e i) y)
  have hmean := hE.integral_comp' (sampleScore (β := α) μ δ n)
  simp only [Function.comp_def] at h
  rw [hmean] at h
  have hmap := (hE.symm E).map_eq
  rw [← hmap] at h
  have h' := HasSubgaussianMGF.of_map E.symm.measurable.aemeasurable h
  have hprod : HasSubgaussianMGF
      (fun x => sampleScore μ δ n x -
        ∫ y, sampleScore μ δ n y ∂Measure.pi (fun _ : Fin n ⊕ Fin n => ν))
      ((n + n : ℝ≥0) * C ^ 2 / 4) (Measure.pi fun _ : Fin n ⊕ Fin n => ν) := by
    simpa only [Function.comp_def, MeasurableEquiv.apply_symm_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_sum, nsmul_eq_mul, Nat.cast_add,
      mul_div_assoc]
      using h'
  have hlaw := sampleLetters_law P Z hZ 0 n
  change P.map (sampleLetters Z 0 n) = Measure.pi (fun _ : Fin n ⊕ Fin n => ν) at hlaw
  rw [← hlaw] at hprod
  have hfinal := HasSubgaussianMGF.of_map (sampleLetters_measurable P Z hZ 0 n).aemeasurable hprod
  have hmean' := integral_map (μ := P) (sampleLetters_measurable P Z hZ 0 n).aemeasurable
    (measurable_of_countable (sampleScore (β := α) μ δ n)).aestronglyMeasurable
  rw [hmean'] at hfinal
  simpa only [Function.comp_def, ← blockScore_sample, blockScore, globalScore] using hfinal

open scoped NNReal in
private lemma globalScore_deviation_le [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    P {ω | ε * n ≤ |globalScore μ δ Z n ω - ∫ η, globalScore μ δ Z n η ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / (1 + μ) ^ 2) * n)) := by
  have h := globalScore_subgaussian P Z hZ μ δ hμ hδ n
  have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le n.cast_nonneg
  have hupper := h.measure_ge_le hεn
  have hlower := h.neg.measure_ge_le hεn
  have hden : 2 * (((n + n : ℝ≥0) * (1 + μ).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) =
      (n : ℝ) * (1 + μ) ^ 2 := by
    push_cast
    rw [Real.coe_toNNReal (1 + μ) (by linarith)]
    ring
  have hexp : -(ε * (n : ℝ)) ^ 2 / (2 * (((n + n : ℝ≥0) * (1 + μ).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
      -(ε ^ 2 / (1 + μ) ^ 2) * n := by
    rw [hden]
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hC : 1 + μ ≠ 0 := by linarith
      field_simp
  rw [hexp] at hupper hlower
  have heq : {ω | ε * n ≤ |globalScore μ δ Z n ω - ∫ η, globalScore μ δ Z n η ∂P|} =
      {ω | ε * n ≤ globalScore μ δ Z n ω - ∫ η, globalScore μ δ Z n η ∂P} ∪
        {ω | ε * n ≤ -(globalScore μ δ Z n ω - ∫ η, globalScore μ δ Z n η ∂P)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  simp only [Pi.neg_apply] at hlower
  have hreal := (measureReal_union_le (μ := P) _ _).trans (add_le_add hupper hlower)
  rw [← heq] at hreal
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  change P.real _ ≤ _
  linarith

private lemma globalScore_centered_tendsto [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (globalScore μ δ Z n ω - ∫ η, globalScore μ δ Z n η ∂P) / n)
      atTop (𝓝 0) := by
  apply ae_tendsto_of_ae_eventually_abs_sub_lt
  intro m
  let ε : ℝ := 1 / ((m : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have ha : -(ε ^ 2 / (1 + μ) ^ 2) < 0 := by
    have hC : 0 < 1 + μ := by linarith
    exact neg_neg_of_pos (div_pos (sq_pos_of_pos hε) (sq_pos_of_pos hC))
  have hsum : Summable (fun n : ℕ => 2 * Real.exp (-(ε ^ 2 / (1 + μ) ^ 2) * n)) := by
    simpa only [mul_comm] using (Real.summable_exp_nat_mul_iff.mpr ha).mul_left 2
  have hfin : (∑' n : ℕ, P {ω | ε * n ≤
      |globalScore μ δ Z n ω - ∫ η, globalScore μ δ Z n η ∂P|}) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_lt_top.ne
      (tsum_le_tsum (globalScore_deviation_le P Z hZ μ δ hμ hδ ε hε))
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω, eventually_gt_atTop 0] with n hn hn0
  simp only [not_le] at hn
  simp only [sub_zero, abs_div, Nat.abs_cast]
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mpr hn

/-- **The growth constant exists** (Arratia and Waterman 1994, p.201, by superadditivity): for
i.i.d. letters from a countable alphabet with measurable singletons, under a probability measure,
and finite penalties `0 ≤ μ`, `0 ≤ δ`, `E S_t / t → a(μ, δ)` and `S_t / t → a(μ, δ)` almost
surely.

Source: Arratia and Waterman (1994), p.201 and equation (6) (p.204). -/
public theorem tendsto_globalScore_div [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    Tendsto (fun t : ℕ => (∫ ω, globalScore μ δ Z t ω ∂P) / t) atTop
        (𝓝 (growthConst P μ δ Z)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => globalScore μ δ Z t ω / t) atTop
        (𝓝 (growthConst P μ δ Z)) := by
  refine ⟨expectedScore_tendsto P Z hZ μ δ hμ hδ, ?_⟩
  filter_upwards [globalScore_centered_tendsto P Z hZ μ δ hμ hδ] with ω hω
  have h := hω.add (expectedScore_tendsto P Z hZ μ δ hμ hδ)
  simpa only [sub_div, sub_add_cancel, zero_add] using h


namespace RectangularAlignment

private noncomputable abbrev rect (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α)
    (i j u v : ℕ) (ω : Ω) := optScore μ δ (window (fun k => Z (.inl k) ω) i u)
      (window (fun k => Z (.inr k) ω) j v)

-- Transposing every matched pair preserves feasibility, equality of letters, and gap cost.
private lemma transpose_le {β : Type*} (μ δ : ℝ) (I J : List β) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    optScore μ δ I J ≤ optScore μ δ J I := by
  classical
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (show IsAlignment I.length J.length ∅ by
    simp [IsAlignment])⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  let S := A.image Prod.swap
  have hs : IsAlignment J.length I.length S := by
    constructor
    · intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (hA.1 p hp).symm
    · intro x hx y hy ne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact ((hA.2 p hp q hq (fun e => ne (e ▸ rfl)))).imp And.symm And.symm
  have eq : alignScore μ δ J I S = alignScore μ δ I J A := by
    rw [alignScore_sum, alignScore_sum]; dsimp only [S]
    rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h),
      Finset.card_image_of_injective _ Prod.swap_injective, Nat.add_comm J.length I.length]
    simp only [Prod.fst_swap, Prod.snd_swap, eq_comm]
  rw [← eq]; exact le_csSup (score_bddAbove μ δ J I hμ hδ) (Set.mem_image_of_mem _ hs)

private def slots (i j u v : ℕ) : Fin u ⊕ Fin v → ℕ ⊕ ℕ :=
  Sum.map (fun k => i + k.val) (fun k => j + k.val)

private lemma slots_inj (i j u v : ℕ) : Function.Injective (slots i j u v) :=
  Sum.map_injective.mpr ⟨fun _ _ h => Fin.ext (Nat.add_left_cancel h),
    fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩

private noncomputable def readScore (μ δ : ℝ) (u v : ℕ) (x : Fin u ⊕ Fin v → α) :=
  optScore μ δ (List.ofFn fun k => x (.inl k)) (List.ofFn fun k => x (.inr k))

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma read_slots (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (i j u v : ℕ) (ω : Ω) :
    readScore μ δ u v (letters Z (slots i j u v) ω) = rect μ δ Z i j u v ω := by
  unfold readScore rect; congr 1 <;> apply List.ext_getElem (by simp [window]) <;>
    intro k hk hk' <;> simp [slots, letters, window, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma read_swap (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (i j u v : ℕ) (ω : Ω)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    readScore μ δ u v (letters Z (Sum.swap ∘ slots i j u v) ω) ≤ rect μ δ Z j i v u ω := by
  apply le_trans _ (transpose_le μ δ _ _ hμ hδ)
  apply le_of_eq; unfold readScore; congr 1 <;> apply List.ext_getElem (by simp [window]) <;>
    intro k hk hk' <;> simp [slots, letters, window, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma same_sample {ι : Type*} [Finite ι] (P : Measure Ω)
    (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) {f k : ι → ℕ ⊕ ℕ}
    (hf : Function.Injective f) (hk : Function.Injective k) :
    IdentDistrib (letters Z f) (letters Z k) P P := by
  let _ := Fintype.ofFinite ι
  have meas (p : ι → ℕ ⊕ ℕ) : Measurable (letters Z p) :=
    measurable_pi_iff.mpr fun x => hZ.measurable (p x)
  exact ⟨(meas f).aemeasurable, (meas k).aemeasurable,
    (selected_law P Z hZ f hf).trans (selected_law P Z hZ k hk).symm⟩

private lemma indep_samples {ι : Type*} (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) {f k : ι → ℕ ⊕ ℕ} (dis : ∀ a b, f a ≠ k b) :
    IndepFun (letters Z f) (letters Z k) P := by
  let S := Set.range f
  let T := Set.range k
  have hdis : Disjoint S T :=
    Set.disjoint_left.mpr fun _ ⟨a, ea⟩ ⟨b, eb⟩ => dis a b (ea.trans eb.symm)
  have h := hZ.indep.indepFun_set S T hdis hZ.measurable
  let reindex (p : ι → ℕ ⊕ ℕ) (x : Set.range p → α) (a : ι) := x ⟨p a, a, rfl⟩
  have hm (p : ι → ℕ ⊕ ℕ) : Measurable (reindex p) :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply _
  exact h.comp (hm f) (hm k)

-- Place two independent copies end to end. The second has its two words swapped,
-- so the concatenated words *both* have length u+v, even for unequal windows.
private lemma square_tail [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (i j u v : ℕ) (s : ℝ) :
    P.real {ω | s ≤ rect μ δ Z i j u v ω} ^ 2 ≤
      P.real {ω | 2 * s ≤ globalScore μ δ Z (u + v) ω} := by
  -- These second windows start exactly where the first ones end.
  let a := slots 0 0 u v
  let b := Sum.swap ∘ slots v u u v
  let event := (readScore (α := α) μ δ u v) ⁻¹' Set.Ici s
  have he : MeasurableSet event := (measurable_of_countable _) measurableSet_Ici
  have ha := slots_inj 0 0 u v
  have hb : Function.Injective b := (Equiv.sumComm ℕ ℕ).injective.comp (slots_inj v u u v)
  have dis : ∀ x y, a x ≠ b y := by
    intro x y; cases x <;> cases y <;> simp [a, b, slots, Function.comp_def] <;> omega
  have eq := (indep_samples P Z hZ dis).measure_inter_preimage_eq_mul event event he he
  have e₁ := (same_sample P Z hZ (slots_inj i j u v) ha).measure_mem_eq he
  have e₂ := (same_sample P Z hZ (slots_inj i j u v) hb).measure_mem_eq he
  let U := {ω | s ≤ rect μ δ Z i j u v ω}
  have eu : (letters Z (slots i j u v) ⁻¹' event) = U := by
    ext ω; change (s ≤ readScore μ δ u v _) ↔ _; rw [read_slots]; rfl
  have inc : (letters Z a ⁻¹' event) ∩ (letters Z b ⁻¹' event) ⊆
      {ω | 2 * s ≤ globalScore μ δ Z (u + v) ω} := by
    intro ω ⟨h₁, h₂⟩
    change s ≤ readScore μ δ u v (letters Z a ω) at h₁
    rw [read_slots] at h₁
    have h₂' := le_trans h₂ (read_swap μ δ Z v u u v ω hμ hδ)
    have sum : rect μ δ Z 0 0 u v ω + rect μ δ Z u v v u ω ≤ globalScore μ δ Z (u + v) ω := by
      unfold globalScore rect
      rw [window_append _ 0 u v, show window (fun k => Z (.inr k) ω) 0 (u + v) =
        window (fun k => Z (.inr k) ω) 0 v ++ window (fun k => Z (.inr k) ω) v u by
          rw [Nat.add_comm, window_append, Nat.zero_add], Nat.zero_add]
      exact optScore_append μ δ _ _ _ _ hμ hδ
    change 2 * s ≤ _; linarith
  rw [eu] at e₁ e₂; rw [← e₁, ← e₂] at eq
  change (P U).toReal ^ 2 ≤ _
  rw [sq, ← ENNReal.toReal_mul, ← eq]
  exact measureReal_mono inc

end RectangularAlignment

/-- **Upper tail for the score of two windows.** Take two positive-length windows of at most $n$
letters each, at arbitrary starting positions in two i.i.d. words from a countable alphabet with
measurable singletons. For finite nonnegative mismatch and deletion penalties $μ,δ$, give each
matched equal pair score $1$, each matched unequal pair score $-μ$, and each unmatched letter
score $-δ$, matching in order. Let $a$ be the supremum of the expected optimal score for two
full words of equal positive length, divided by that length. If $a \ge 0$, then for $ε>0$ the
probability that the optimal window score is at least $(a+ε)n$ is at most $\exp(-ε^2n/(1+μ)^2)$.

Source: derived here. -/
public theorem prob_windowScore_ge_growth_add_le [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (ha : 0 ≤ growthConst P μ δ Z)
    (i j u v n : ℕ) (hu : 0 < u) (hv : 0 < v) (hun : u ≤ n) (hvn : v ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | (growthConst P μ δ Z + ε) * n ≤ optScore μ δ
      (window (fun k => Z (.inl k) ω) i u) (window (fun k => Z (.inr k) ω) j v)} ≤
        Real.exp (-(ε ^ 2 / (1 + μ) ^ 2) * n) := by
  let m := u + v
  let a := growthConst P μ δ Z
  let s := (a + ε) * n
  let E := ∫ ω, globalScore μ δ Z m ω ∂P
  have hm : 0 < m := by dsimp [m]; omega
  have hn : 0 < n := hu.trans_le hun
  have mn : (m : ℝ) ≤ 2 * n := by exact_mod_cast (show m ≤ 2 * n by dsimp [m]; omega)
  have mean : E ≤ a * m := by
    have B : BddAbove (Set.range fun k : ℕ => (∫ ω, globalScore μ δ Z (k + 1) ω ∂P) / (k + 1)) := by
      refine ⟨1, ?_⟩; rintro _ ⟨k, rfl⟩
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mpr
      simpa using expectedScore_le P Z hZ μ δ hμ hδ (k + 1)
    have h := le_ciSup B (m - 1)
    change (∫ ω, globalScore μ δ Z (m - 1 + 1) ω ∂P) / ((m - 1 : ℕ) + 1 : ℝ) ≤ a at h
    have em : m - 1 + 1 = m := by omega
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, em] at h
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp h
  let T := {ω | (2 * ε * n) ≤ globalScore μ δ Z m ω - E}
  have inc : {ω | 2 * s ≤ globalScore μ δ Z m ω} ⊆ T := by
    intro ω h
    change 2 * ((a + ε) * n) ≤ globalScore μ δ Z m ω at h
    change 2 * ε * n ≤ globalScore μ δ Z m ω - E
    linarith only [h, mean, mul_le_mul_of_nonneg_left mn (show 0 ≤ a from ha)]
  have hsq := (RectangularAlignment.square_tail P Z hZ μ δ hμ hδ i j u v s).trans
    (measureReal_mono inc)
  have subg := (globalScore_subgaussian P Z hZ μ δ hμ hδ m).measure_ge_le
    (show 0 ≤ 2 * ε * (n : ℝ) by positivity)
  have hc : 0 < 1 + μ := by linarith
  have d : 2 * (((m + m : NNReal) * (1 + μ).toNNReal ^ 2 / 4 : NNReal) : ℝ) =
      (m : ℝ) * (1 + μ) ^ 2 := by push_cast; rw [Real.coe_toNNReal _ hc.le]; ring
  rw [d] at subg
  have ex : -(2 * ε * (n : ℝ)) ^ 2 / ((m : ℝ) * (1 + μ) ^ 2) ≤
      2 * (-(ε ^ 2 / (1 + μ) ^ 2) * n) := by
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left mn (show 0 ≤ 2 * ε ^ 2 * (n : ℝ) by positivity)]
  have h := hsq.trans (subg.trans (Real.exp_le_exp.mpr ex))
  rw [two_mul, Real.exp_add, ← sq] at h
  exact le_of_sq_le_sq h (Real.exp_pos _).le

end WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted

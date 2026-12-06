/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.AlternatingEulerianTours
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Alternating Eulerian tours and copy-number balance: examples

* The reference chromosome `I_1 I_2 I_3` is an alternating Eulerian tour of its reference
  multiplicities.
* The tandem duplication `I_1 I_2 I_2 I_3`, the deletion `I_1 I_3` and the inversion
  `I_1 -I_2 I_3` are alternating Eulerian tours of their multiplicities, which are balanced;
  reordered or incomplete walks are not.
* A reciprocal translocation between the chromosomes `I_1 I_2` and `I_3 I_4` gives two telomeric
  trails, the cancer chromosomes `I_1 I_4` and `I_3 I_2` (Theorem 2).
* Balanced multiplicities without tours: two copies of a single interval, and a duplication cycle
  that avoids the telomeres, which is instead a closed alternating trail.
* Poisson likelihood: the minimizer `r / ρ`, convexity at a midpoint, the duplication
  multiplicities as the maximum-likelihood fit of read counts `10, 20, 10`, and the equivalence of
  that fit with maximizing the Poisson likelihood among balanced multiplicities, which also covers
  the balanced zero multiplicity of zero likelihood.
-/

public section

open Domains.Biology.CancerGenomics.AlternatingEulerianTours
open Domains.Biology.CancerGenomics.AlternatingEulerianTours.IntervalAdjacencyGraph
open MeasureTheory MathlibExt.Probability.PoissonWeakConvergence
open scoped NNReal

namespace DomainsTest.Biology.CancerGenomics.AlternatingEulerianTours

/-! ### The reference chromosome -/

-- The reference tour reads `s_1 → t_1 → s_2 → t_2 → s_3 → t_3`.
example : referenceTour 2 Unit (Fin.last 2) =
    [⟨⟨.interval 0, ⟨0, Nat.one_pos⟩⟩, .s 0, .t 0⟩, ⟨⟨.reference 0, ⟨0, Nat.one_pos⟩⟩, .t 0, .s 1⟩,
      ⟨⟨.interval 1, ⟨0, Nat.one_pos⟩⟩, .s 1, .t 1⟩, ⟨⟨.reference 1, ⟨0, Nat.one_pos⟩⟩, .t 1, .s 2⟩,
      ⟨⟨.interval 2, ⟨0, Nat.one_pos⟩⟩, .s 2, .t 2⟩] := by
  decide +kernel

example : tandemDuplicationGraph.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 2))
    (referenceTour 2 Unit (Fin.last 2)) := by
  decide +kernel

example : tandemDuplicationGraph.Balanced (oneChromosomeTelomeres 2) referenceMultiplicity :=
  balanced_referenceMultiplicity

-- Theorem 1 for the duplication graph, from the reference genome.
example : ∃ μ, tandemDuplicationGraph.Balanced (oneChromosomeTelomeres 2) μ :=
  exists_balanced_iff_exists_isAlternatingEulerianTour.2
    ⟨_, _, isAlternatingEulerianTour_referenceTour⟩

/-! ### A tandem duplication: `I_1 I_2 I_2 I_3` -/

/-- Multiplicities of the tandem duplication `I_1 I_2 I_2 I_3`. -/
def dupMult : Edge (Fin 3) (Fin 2) Unit → ℕ
  | .interval j => if j = 1 then 2 else 1
  | .reference _ => 1
  | .variant _ => 1

/-- The tandem duplication as a walk: `s_1 → t_1 → s_2 → t_2 → s_2 → t_2 → s_3 → t_3`, through
both copies of the interval edge of `I_2` and the duplication edge `(t_2, s_2)`. -/
def dupTour : List (Step dupMult) :=
  [⟨⟨.interval 0, ⟨0, by decide⟩⟩, .s 0, .t 0⟩,
    ⟨⟨.reference 0, ⟨0, by decide⟩⟩, .t 0, .s 1⟩,
    ⟨⟨.interval 1, ⟨0, by decide⟩⟩, .s 1, .t 1⟩,
    ⟨⟨.variant (), ⟨0, by decide⟩⟩, .t 1, .s 1⟩,
    ⟨⟨.interval 1, ⟨1, by decide⟩⟩, .s 1, .t 1⟩,
    ⟨⟨.reference 1, ⟨0, by decide⟩⟩, .t 1, .s 2⟩,
    ⟨⟨.interval 2, ⟨0, by decide⟩⟩, .s 2, .t 2⟩]

theorem dupTour_isAlternatingEulerianTour :
    tandemDuplicationGraph.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 2)) dupTour := by
  decide +kernel

theorem dupMult_balanced :
    tandemDuplicationGraph.Balanced (oneChromosomeTelomeres 2) dupMult :=
  balanced_of_isAlternatingEulerianTour _ (by simp [oneChromosomeTelomeres])
    (by simp [oneChromosomeTelomeres]) dupTour_isAlternatingEulerianTour

-- The balance conditions checked vertex by vertex.
example : ∀ v : IntervalEnd (Fin 3), v ∉ oneChromosomeTelomeres 2 →
    dupMult (.interval v.interval) =
      (∑ r with v ∈ tandemDuplicationGraph.edgeEnds (.reference r), dupMult (.reference r)) +
        ∑ a with v ∈ tandemDuplicationGraph.variantEdge a, dupMult (.variant a) := by
  intro v hv
  rcases v with j | j <;> fin_cases j
  all_goals first
    | decide
    | exact absurd (by simp [oneChromosomeTelomeres]) hv

-- Condition (1) fails at the telomere `s_1`, which `T` excludes.
example : dupMult (.interval 0) ≠
    (∑ r with IntervalEnd.s 0 ∈ tandemDuplicationGraph.edgeEnds (.reference r),
        dupMult (.reference r)) +
      ∑ a with IntervalEnd.s 0 ∈ tandemDuplicationGraph.variantEdge a, dupMult (.variant a) := by
  decide

-- The tour forces one copy of each telomeric interval edge.
example : dupMult (.interval 0) = 1 :=
  interval_zero_eq_one_of_isAlternatingEulerianTour (fun _ => by decide)
    dupTour_isAlternatingEulerianTour

-- Traversing the duplication edge before the first copy of `I_2` is no walk.
example : ¬ tandemDuplicationGraph.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 2))
    ([⟨⟨.interval 0, ⟨0, by decide⟩⟩, .s 0, .t 0⟩,
      ⟨⟨.reference 0, ⟨0, by decide⟩⟩, .t 0, .s 1⟩,
      ⟨⟨.variant (), ⟨0, by decide⟩⟩, .t 1, .s 1⟩,
      ⟨⟨.interval 1, ⟨0, by decide⟩⟩, .s 1, .t 1⟩,
      ⟨⟨.interval 1, ⟨1, by decide⟩⟩, .s 1, .t 1⟩,
      ⟨⟨.reference 1, ⟨0, by decide⟩⟩, .t 1, .s 2⟩,
      ⟨⟨.interval 2, ⟨0, by decide⟩⟩, .s 2, .t 2⟩] : List (Step dupMult)) := by
  decide +kernel

-- The reference walk is an alternating trail of `G_μ` that misses the duplicated copies.
example : tandemDuplicationGraph.IsAlternatingTrail (.s 0) (.t (Fin.last 2))
      ([⟨⟨.interval 0, ⟨0, by decide⟩⟩, .s 0, .t 0⟩,
        ⟨⟨.reference 0, ⟨0, by decide⟩⟩, .t 0, .s 1⟩,
        ⟨⟨.interval 1, ⟨0, by decide⟩⟩, .s 1, .t 1⟩,
        ⟨⟨.reference 1, ⟨0, by decide⟩⟩, .t 1, .s 2⟩,
        ⟨⟨.interval 2, ⟨0, by decide⟩⟩, .s 2, .t 2⟩] : List (Step dupMult)) ∧
    ¬ tandemDuplicationGraph.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 2))
      ([⟨⟨.interval 0, ⟨0, by decide⟩⟩, .s 0, .t 0⟩,
        ⟨⟨.reference 0, ⟨0, by decide⟩⟩, .t 0, .s 1⟩,
        ⟨⟨.interval 1, ⟨0, by decide⟩⟩, .s 1, .t 1⟩,
        ⟨⟨.reference 1, ⟨0, by decide⟩⟩, .t 1, .s 2⟩,
        ⟨⟨.interval 2, ⟨0, by decide⟩⟩, .s 2, .t 2⟩] : List (Step dupMult)) := by
  decide +kernel

/-! ### A deletion: `I_1 I_3` -/

/-- One chromosome `I_1 I_2 I_3` with the deletion edge `(t_1, s_3)`. -/
abbrev deletionGraph : IntervalAdjacencyGraph (Fin 3) (Fin 2) Unit :=
  oneChromosome 2 (fun _ => s(.t 0, .s 2)) fun _ => by simp

/-- Multiplicities of the deletion `I_1 I_3`. -/
def delMult : Edge (Fin 3) (Fin 2) Unit → ℕ
  | .interval j => if j = 1 then 0 else 1
  | .reference _ => 0
  | .variant _ => 1

theorem delTour_isAlternatingEulerianTour :
    deletionGraph.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 2))
      ([⟨⟨.interval 0, ⟨0, by decide⟩⟩, .s 0, .t 0⟩,
        ⟨⟨.variant (), ⟨0, by decide⟩⟩, .t 0, .s 2⟩,
        ⟨⟨.interval 2, ⟨0, by decide⟩⟩, .s 2, .t 2⟩] : List (Step delMult)) := by
  decide +kernel

example : deletionGraph.Balanced (oneChromosomeTelomeres 2) delMult :=
  balanced_of_isAlternatingEulerianTour _ (by simp [oneChromosomeTelomeres])
    (by simp [oneChromosomeTelomeres]) delTour_isAlternatingEulerianTour

-- Keeping the deleted interval breaks balance at `s_2`.
example : ¬ deletionGraph.Balanced (oneChromosomeTelomeres 2)
    (fun e => if e = .interval 1 then 1 else delMult e) := by
  intro h
  have := h (.s 1) (by simp [oneChromosomeTelomeres])
  revert this
  decide

/-! ### An inversion: `I_1 -I_2 I_3` -/

/-- One chromosome `I_1 I_2 I_3` with the inversion edges `(t_1, t_2)` and `(s_2, s_3)`. -/
abbrev inversionGraph : IntervalAdjacencyGraph (Fin 3) (Fin 2) Bool :=
  oneChromosome 2 (fun b => if b then s(.t 0, .t 1) else s(.s 1, .s 2)) fun b => by
    cases b <;> simp

/-- Multiplicities of the inversion `I_1 -I_2 I_3`. -/
def invMult : Edge (Fin 3) (Fin 2) Bool → ℕ
  | .interval _ => 1
  | .reference _ => 0
  | .variant _ => 1

-- The middle interval is traversed from `t_2` to `s_2`.
theorem invTour_isAlternatingEulerianTour :
    inversionGraph.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 2))
      ([⟨⟨.interval 0, ⟨0, by decide⟩⟩, .s 0, .t 0⟩,
        ⟨⟨.variant true, ⟨0, by decide⟩⟩, .t 0, .t 1⟩,
        ⟨⟨.interval 1, ⟨0, by decide⟩⟩, .t 1, .s 1⟩,
        ⟨⟨.variant false, ⟨0, by decide⟩⟩, .s 1, .s 2⟩,
        ⟨⟨.interval 2, ⟨0, by decide⟩⟩, .s 2, .t 2⟩] : List (Step invMult)) := by
  decide +kernel

example : inversionGraph.Balanced (oneChromosomeTelomeres 2) invMult :=
  balanced_of_isAlternatingEulerianTour _ (by simp [oneChromosomeTelomeres])
    (by simp [oneChromosomeTelomeres]) invTour_isAlternatingEulerianTour

/-! ### Two chromosomes: a reciprocal translocation -/

/-- Reference chromosomes `I_1 I_2` and `I_3 I_4` (intervals `0, 1` and `2, 3`) with the
reciprocal translocation edges `(t_1, s_4)` and `(t_3, s_2)`. -/
def translocationGraph : IntervalAdjacencyGraph (Fin 4) (Fin 2) (Fin 2) where
  refPrev r := if r = 0 then 0 else 2
  refNext r := if r = 0 then 1 else 3
  refPrev_injective := by decide
  refNext_injective := by decide
  variantEdge a := if a = 0 then s(.t 0, .s 3) else s(.t 2, .s 1)
  variantEdge_not_isDiag := by decide

/-- The telomeres of the two reference chromosomes. -/
def translocationTelomeres : Set (IntervalEnd (Fin 4)) := {.s 0, .t 1, .s 2, .t 3}

/-- One copy of every interval edge and of both translocation edges. -/
def transMult : Edge (Fin 4) (Fin 2) (Fin 2) → ℕ
  | .interval _ => 1
  | .reference _ => 0
  | .variant _ => 1

/-- The cancer chromosomes `I_1 I_4` and `I_3 I_2`. -/
def transTrails : List (List (Step transMult)) :=
  [[⟨⟨.interval 0, ⟨0, by decide⟩⟩, .s 0, .t 0⟩,
      ⟨⟨.variant 0, ⟨0, by decide⟩⟩, .t 0, .s 3⟩,
      ⟨⟨.interval 3, ⟨0, by decide⟩⟩, .s 3, .t 3⟩],
    [⟨⟨.interval 2, ⟨0, by decide⟩⟩, .s 2, .t 2⟩,
      ⟨⟨.variant 1, ⟨0, by decide⟩⟩, .t 2, .s 1⟩,
      ⟨⟨.interval 1, ⟨0, by decide⟩⟩, .s 1, .t 1⟩]]

theorem transTrails_isTelomericDecomposition :
    translocationGraph.IsTelomericDecomposition translocationTelomeres transTrails := by
  refine ⟨fun ds hds => ?_, by decide +kernel, by decide +kernel⟩
  simp only [transTrails, List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl
  · exact ⟨⟨.s 0, by simp [translocationTelomeres], .t 3, by simp [translocationTelomeres],
      by decide +kernel⟩, rfl, rfl⟩
  · exact ⟨⟨.s 2, by simp [translocationTelomeres], .t 1, by simp [translocationTelomeres],
      by decide +kernel⟩, rfl, rfl⟩

example : translocationGraph.Balanced translocationTelomeres transMult :=
  balanced_of_isTelomericDecomposition _ transTrails_isTelomericDecomposition

-- Theorem 2 for the translocation graph.
example : ∃ μ, translocationGraph.Balanced translocationTelomeres μ :=
  (exists_balanced_iff_exists_isTelomericDecomposition _ _).2
    ⟨transMult, transTrails, transTrails_isTelomericDecomposition⟩

-- Without the translocation edges, the interval edges alone are not balanced at `t_1`.
example : ¬ translocationGraph.Balanced translocationTelomeres
    (fun e => if e.isInterval then 1 else 0) := by
  intro h
  have := h (.t 0) (by simp [translocationTelomeres])
  revert this
  decide

/-! ### Balance without tours -/

example : ∃ μ, singleInterval.Balanced (oneChromosomeTelomeres 0) μ ∧
    ∀ ds : List (Step μ), ¬ singleInterval.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 0)) ds :=
  ⟨doubleInterval, balanced_doubleInterval, not_isAlternatingEulerianTour_doubleInterval⟩

-- One copy of the single interval edge is a tour.
example : singleInterval.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 0))
    (referenceTour 0 Empty (Fin.last 0)) :=
  isAlternatingEulerianTour_referenceTour

example : tandemDuplicationGraph.Balanced (oneChromosomeTelomeres 2) cycleMultiplicity ∧
    (∀ ds : List (Step cycleMultiplicity),
      ¬ tandemDuplicationGraph.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 2)) ds) ∧
    ∀ dss : List (List (Step cycleMultiplicity)),
      ¬ tandemDuplicationGraph.IsTelomericDecomposition (oneChromosomeTelomeres 2) dss :=
  ⟨balanced_cycleMultiplicity, not_isAlternatingEulerianTour_cycle,
    not_isTelomericDecomposition_cycle⟩

/-- The duplication cycle `s_2 → t_2 → s_2` as a closed alternating trail. -/
def cycleTrail : List (Step cycleMultiplicity) :=
  [⟨⟨.interval 1, ⟨0, by decide⟩⟩, .s 1, .t 1⟩, ⟨⟨.variant (), ⟨0, by decide⟩⟩, .t 1, .s 1⟩]

example : tandemDuplicationGraph.IsTrailDecomposition (oneChromosomeTelomeres 2) [cycleTrail] := by
  refine ⟨fun ds hds => ?_, by decide +kernel, by decide +kernel⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  subst hds
  refine Or.inr ⟨⟨.s 1, by decide +kernel⟩, fun d hd => ?_, _, rfl, _, rfl, by decide⟩
  simp only [cycleTrail, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> simp [oneChromosomeTelomeres]

-- The fixed-`μ` characterization applies: the telomeres meet only interval edges.
example : ∃ dss : List (List (Step cycleMultiplicity)),
    tandemDuplicationGraph.IsTrailDecomposition (oneChromosomeTelomeres 2) dss :=
  (balanced_iff_exists_isTrailDecomposition _ (by
    simp only [oneChromosomeTelomeres, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro v (rfl | rfl) <;> decide)).1 balanced_cycleMultiplicity

/-! ### Poisson likelihood -/

-- With `20` reads and `10` expected reads per copy, two copies fit best.
example : poissonTerm 10 20 2 = 20 - 20 * Real.log 20 := by
  rw [show (2 : ℝ) = 20 / 10 by norm_num, poissonTerm_div (by norm_num)]

example : poissonTerm 10 20 2 < poissonTerm 10 20 3 := by
  have hle := poissonTerm_div_le (ρ := 10) (r := 20) (x := 3) (by norm_num) (by norm_num)
    (by norm_num)
  have hne := (poissonTerm_eq_div_iff (ρ := 10) (r := 20) (x := 3) (by norm_num) (by norm_num)
    (by norm_num)).not.2 (by norm_num)
  rw [show (20 : ℝ) / 10 = 2 by norm_num] at hle hne
  exact lt_of_le_of_ne hle (Ne.symm hne)

-- No reads: halving the multiplicity always lowers the term.
example : poissonTerm 10 0 1 < poissonTerm 10 0 2 := by
  simpa using poissonTerm_zero_half_lt (ρ := 10) (x := 2) (by norm_num) (by norm_num)

-- Convexity at a midpoint.
example : poissonTerm 1 2 2 ≤ (poissonTerm 1 2 1 + poissonTerm 1 2 3) / 2 := by
  have h := (convexOn_poissonTerm (ρ := 1) (r := 2) (by norm_num) (by norm_num)).2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  convert h using 2 <;> ring

-- Read counts `10, 20, 10` at `10` expected reads per copy: the duplication fits exactly.
theorem dupMult_isMaxLikelihood :
    tandemDuplicationGraph.IsMaxLikelihood (oneChromosomeTelomeres 2) (fun _ => 10)
      (fun j => if j = 1 then 20 else 10) dupMult :=
  isMaxLikelihood_of_mul_eq _ dupMult_balanced (by
    intro j
    fin_cases j <;> norm_num [dupMult])

-- Every interval has a positive expected count, so the likelihood of the counts is positive.
example : 0 < likelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10) dupMult :=
  positiveLikelihood_iff.1 (by
    intro j _
    fin_cases j <;> norm_num [dupMult])

-- Its negative logarithm is objective (2) plus `∑_j log r_j!`.
example : -Real.log (likelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10) dupMult) =
    negLogLikelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10)
        (fun j => (dupMult (.interval j) : ℝ)) +
      ∑ j : Fin 3, Real.log (if j = 1 then 20 else 10 : ℕ).factorial :=
  neg_log_likelihood dupMult_isMaxLikelihood.2.1

-- The equivalence: the duplication maximizes the Poisson likelihood among balanced
-- multiplicities.
theorem dupMult_likelihood_max :
    tandemDuplicationGraph.Balanced (oneChromosomeTelomeres 2) dupMult ∧
      0 < likelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10) dupMult ∧
      ∀ ν, tandemDuplicationGraph.Balanced (oneChromosomeTelomeres 2) ν →
        likelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10) ν ≤
          likelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10) dupMult :=
  (isMaxLikelihood_iff _).1 dupMult_isMaxLikelihood

-- The converse direction recovers the maximum-likelihood solution of (2)–(3).
example : tandemDuplicationGraph.IsMaxLikelihood (oneChromosomeTelomeres 2) (fun _ => 10)
    (fun j => if j = 1 then 20 else 10) dupMult :=
  (isMaxLikelihood_iff _).2 dupMult_likelihood_max

-- The zero multiplicity is balanced but has zero likelihood for these counts, so it is among the
-- multiplicities the likelihood comparison covers and `IsMaxLikelihood` excludes.
theorem zero_balanced :
    tandemDuplicationGraph.Balanced (oneChromosomeTelomeres 2)
      (0 : Edge (Fin 3) (Fin 2) Unit → ℕ) := by
  intro v _
  rcases v with j | j <;> fin_cases j <;> decide

theorem likelihood_zero :
    likelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10)
      (0 : Edge (Fin 3) (Fin 2) Unit → ℕ) = 0 :=
  likelihood_eq_zero_of_not_positiveLikelihood fun h => by
    have h0 := h 0 (by decide)
    simp at h0

example : likelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10)
      (0 : Edge (Fin 3) (Fin 2) Unit → ℕ) <
    likelihood (fun _ => 10) (fun j => if j = 1 then 20 else 10) dupMult := by
  rw [likelihood_zero]
  exact dupMult_likelihood_max.2.1

example : ¬ tandemDuplicationGraph.IsMaxLikelihood (oneChromosomeTelomeres 2) (fun _ => 10)
    (fun j => if j = 1 then 20 else 10) (0 : Edge (Fin 3) (Fin 2) Unit → ℕ) := by
  rw [isMaxLikelihood_iff, likelihood_zero]
  exact fun h => lt_irrefl _ h.2.1

end DomainsTest.Biology.CancerGenomics.AlternatingEulerianTours

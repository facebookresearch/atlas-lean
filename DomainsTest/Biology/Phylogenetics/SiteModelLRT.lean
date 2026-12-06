/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SiteModelLRT
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for site-model likelihood ratio tests

Codon data on two codon states with unequal frequencies `1/4, 3/4`:

* `CodonModelData.siteLik` unfolds to the column likelihood of the Goldman–Yang matrix; on a
  one-leaf tree it is the frequency of the observed codon (`3/4`, not `1/4`), and on a cherry with
  branches of length `0`, for agreeing leaves it is the frequency of the shared codon (`3/4` when
  both leaves show codon `1`), and `0` for disagreeing ones.
* `CodonModelData.IsAdmissible` holds for the one-leaf data and fails for each violated clause
  alone (a branch of length `0`, a negative frequency, frequencies summing to `1/2`, `κ < 0`).
* `SiteModel.siteLik` of M0, M1a, M2a, M7 and M8 at concrete parameters, with unequal class
  proportions, unfolds to the stated mixtures; `SiteModel.logLik` adds the logarithms over sites.
* `SiteModel.maxLogLik` is a supremum: for a model whose log-likelihood `log (3 θ / 4)` increases
  on `θ ∈ [1/4, 1/2]` it is `log (3/8)`; M1a on one-leaf data has the constant value `log (1/4)`.
* `SiteModel.IsAdmissible` fails for each violated clause alone; `SiteModel.HasPositiveSelection`
  holds for M2a with `p₂ = 1/2` and fails for `p₂ = 0` and for M1a.
* `LRTRejects` unfolds with `2` degrees of freedom for both pairs, does not reject M1a on one-leaf
  data, and rejects a null whose likelihood is scaled by `1/1000`.
* The parameter sets of M0, M1a, M2a, M7 and M8 contain admissible vectors and exclude vectors on
  the excluded boundaries (`ω = 0`, `ω₀ = 1`, `ω₂ = 1`, `p = 0`, `ω_s = 1`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Real
open MathlibExt.Biology.Phylogenetics.CodonModel Cslib.Bioinformatics.Phylogenetics
open MathlibExt.Probability.Statistics.NestedMixtureLRT
open Domains.Biology.Phylogenetics.SiteModelLRT

namespace DomainsTest.Biology.Phylogenetics.SiteModelLRT

/-- Two codon states with unequal frequencies on a one-leaf tree, `κ = 2`. -/
noncomputable def leafData : CodonModelData Unit (Fin 2) (Fin 2) where
  tree := .leaf ()
  freq := ![1 / 4, 3 / 4]
  nuc := ![![0, 0, 0], ![0, 0, 1]]
  aa := id
  κ := 2

/-- The same codons on a cherry whose two branches have length `0`. -/
noncomputable def cherryData : CodonModelData (Fin 2) (Fin 2) (Fin 2) where
  tree := .node 0 (.leaf 0) 0 (.leaf 1)
  freq := ![1 / 4, 3 / 4]
  nuc := ![![0, 0, 0], ![0, 0, 1]]
  aa := id
  κ := 2

/-- `CodonModelData.siteLik` is the column likelihood of the Goldman–Yang matrix. -/
example {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (D : CodonModelData Lf ι α)
    (ω : ℝ) (x : Lf → ι) :
    D.siteLik ω x = D.tree.columnLik (gyRate D.freq D.nuc D.aa D.κ ω) D.freq x := rfl

/-- On a one-leaf tree the site likelihood is the frequency of the observed codon. -/
lemma leafData_siteLik (ω : ℝ) (c : Fin 2) :
    leafData.siteLik ω (fun _ => c) = ![1 / 4, 3 / 4] c := by
  simp [CodonModelData.siteLik, BranchLengthTree.columnLik, BranchLengthTree.toTree, leafData,
    FelsensteinPruning.likelihood_eq_sum_prune, FelsensteinPruning.prune, Pi.single_apply]

/-- The observed codon `1` has likelihood `3/4`, not `1/4`. -/
example (ω : ℝ) : leafData.siteLik ω (fun _ => 1) = 3 / 4 := by
  rw [leafData_siteLik]
  rfl

/-- On a cherry with branches of length `0`, agreeing leaves showing codon `1` have likelihood
`3/4`. -/
example (ω : ℝ) : cherryData.siteLik ω ![1, 1] = 3 / 4 := by
  simp [CodonModelData.siteLik, BranchLengthTree.columnLik, BranchLengthTree.toTree, cherryData,
    FelsensteinPruning.likelihood_eq_sum_prune, FelsensteinPruning.prune, Pi.single_apply,
    ctmcTransition_zero, Matrix.one_apply]

/-- On a cherry with branches of length `0`, disagreeing leaves have likelihood `0`. -/
example (ω : ℝ) : cherryData.siteLik ω ![0, 1] = 0 := by
  simp [CodonModelData.siteLik, BranchLengthTree.columnLik, BranchLengthTree.toTree, cherryData,
    FelsensteinPruning.likelihood_eq_sum_prune, FelsensteinPruning.prune, Pi.single_apply,
    ctmcTransition_zero, Matrix.one_apply]

/-- The one-leaf data are admissible. -/
lemma leafData_isAdmissible : leafData.IsAdmissible := by
  refine ⟨trivial, fun i => ?_, by simp [leafData, Fin.sum_univ_two]; norm_num, by
    norm_num [leafData]⟩
  fin_cases i <;> norm_num [leafData]

/-- A branch of length `0` violates admissibility. -/
example : ¬ cherryData.IsAdmissible := fun h => (lt_irrefl (0 : ℝ)) h.1.1

/-- A negative frequency violates admissibility, even when the frequencies sum to `1`. -/
example : ¬ ({ leafData with freq := ![2, -1] } :
    CodonModelData Unit (Fin 2) (Fin 2)).IsAdmissible :=
  fun h => by have := h.2.1 1; norm_num at this

/-- Frequencies summing to `1/2` violate admissibility. -/
example : ¬ ({ leafData with freq := ![1 / 4, 1 / 4] } :
    CodonModelData Unit (Fin 2) (Fin 2)).IsAdmissible :=
  fun h => by have := h.2.2.1; simp [Fin.sum_univ_two] at this; norm_num at this

/-- A negative transition/transversion ratio violates admissibility. -/
example : ¬ ({ leafData with κ := -1 } : CodonModelData Unit (Fin 2) (Fin 2)).IsAdmissible :=
  fun h => by have := h.2.2.2; norm_num at this

/-- M0 has one class with proportion `1` and ratio `ω`. -/
example {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (D : CodonModelData Lf ι α)
    (x : Lf → ι) : m0.siteLik D ![2] x = D.siteLik 2 x := by
  simp [SiteModel.siteLik, mixtureLik]

/-- M1a at `(p₀, ω₀) = (1/4, 1/2)` mixes `ω = 1/2` with weight `1/4` and `ω = 1` with `3/4`. -/
example {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (D : CodonModelData Lf ι α)
    (x : Lf → ι) :
    m1a.siteLik D ![1 / 4, 1 / 2] x = 1 / 4 * D.siteLik (1 / 2) x + 3 / 4 * D.siteLik 1 x := by
  simp [SiteModel.siteLik, mixtureLik, Fin.sum_univ_two]
  norm_num

/-- M2a at `(1/5, 3/10, 1/2, 3)`: classes `(1/5, 1/2)`, `(3/10, 1)` and `(1/2, 3)`. -/
example {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (D : CodonModelData Lf ι α)
    (x : Lf → ι) :
    m2a.siteLik D ![1 / 5, 3 / 10, 1 / 2, 3] x =
      1 / 5 * D.siteLik (1 / 2) x + 3 / 10 * D.siteLik 1 x + 1 / 2 * D.siteLik 3 x := by
  simp [SiteModel.siteLik, mixtureLik, Fin.sum_univ_three]
  norm_num

/-- M7 with two classes at `(p, q)`: the two beta class medians, each with weight `1/2`. -/
example {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (D : CodonModelData Lf ι α)
    (x : Lf → ι) (p q : ℝ) :
    (m7 2).siteLik D ![p, q] x =
      1 / 2 * D.siteLik (classMedian (betaMeasure p q) 2 0) x +
        1 / 2 * D.siteLik (classMedian (betaMeasure p q) 2 1) x := by
  simp [SiteModel.siteLik, mixtureLik, Fin.sum_univ_two]

/-- M8 with two beta classes at `(1/2, p, q, 3)`: weights `1/4, 1/4` and `1/2` on `ω_s = 3`. -/
example {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (D : CodonModelData Lf ι α)
    (x : Lf → ι) (p q : ℝ) :
    (m8 2).siteLik D ![1 / 2, p, q, 3] x =
      1 / 4 * D.siteLik (classMedian (betaMeasure p q) 2 0) x +
        1 / 4 * D.siteLik (classMedian (betaMeasure p q) 2 1) x + 1 / 2 * D.siteLik 3 x := by
  simp [SiteModel.siteLik, mixtureLik, Fin.sum_univ_three, Fin.snoc]
  norm_num

/-- The log-likelihood adds the logarithms over sites: `log (3/4) + log (1/4)` for M0. -/
example : m0.logLik leafData ![2] ![fun _ => 1, fun _ => 0] = log (3 / 4) + log (1 / 4) := by
  simp [SiteModel.logLik, mixtureLogLik, mixtureLik, Fin.sum_univ_two, leafData_siteLik]

/-- A one-parameter model whose single class has proportion `θ` on `[1/4, 1/2]`. -/
noncomputable abbrev scaled : SiteModel where
  dim := 1
  K := 1
  space := {θ | 1 / 4 ≤ θ 0 ∧ θ 0 ≤ 1 / 2}
  prop := fun θ _ => θ 0
  omega := fun _ _ => 1

/-- The maximized log-likelihood is the supremum `log (3/8)`, attained at `θ = 1/2`. -/
example : scaled.maxLogLik leafData ![fun _ => 1] = log (3 / 8) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨![1 / 2], ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · simp [scaled, SiteModel.logLik, mixtureLogLik, mixtureLik, leafData_siteLik]
    norm_num
  · rintro _ ⟨θ, ⟨h1, h2⟩, rfl⟩
    have hl : leafData.siteLik 1 (fun _ => 1) = 3 / 4 := by
      rw [leafData_siteLik]
      rfl
    simp only [scaled, SiteModel.logLik, mixtureLogLik, mixtureLik]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one, hl]
    exact log_le_log (by nlinarith) (by nlinarith)

/-- M1a on one-leaf data: every parameter gives `log (1/4)`, so the maximum is `log (1/4)`. -/
lemma m1a_maxLogLik_leaf : m1a.maxLogLik leafData ![fun _ => 0] = log (1 / 4) := by
  have h : (fun θ => m1a.logLik leafData θ ![fun _ => 0]) = fun _ => log (1 / 4) := by
    funext θ
    simp [SiteModel.logLik, mixtureLogLik, mixtureLik, Fin.sum_univ_two, leafData_siteLik]
    ring_nf
    rw [one_div, log_inv]
  rw [SiteModel.maxLogLik, h, Set.Nonempty.image_const ⟨![1 / 2, 1 / 2], by
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩, csSup_singleton]

/-- M2a on one-leaf data also has maximum `log (1/4)`. -/
lemma m2a_maxLogLik_leaf : m2a.maxLogLik leafData ![fun _ => 0] = log (1 / 4) := by
  have h : (fun θ => m2a.logLik leafData θ ![fun _ => 0]) = fun _ => log (1 / 4) := by
    funext θ
    simp [SiteModel.logLik, mixtureLogLik, mixtureLik, Fin.sum_univ_three, leafData_siteLik]
    ring_nf
    rw [one_div, log_inv]
  rw [SiteModel.maxLogLik, h, Set.Nonempty.image_const ⟨![1 / 4, 1 / 4, 1 / 2, 2], by
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩,
    csSup_singleton]

/-- One class with proportion `1` and the negative ratio `-1`. -/
noncomputable abbrev negRatio : SiteModel where
  dim := 0
  K := 1
  space := Set.univ
  prop := fun _ _ => 1
  omega := fun _ _ => -1

/-- One class with proportion `1/2` and ratio `1`. -/
noncomputable abbrev halfProp : SiteModel where
  dim := 0
  K := 1
  space := Set.univ
  prop := fun _ _ => 1 / 2
  omega := fun _ _ => 1

/-- Two classes with proportions `2, -1` and ratio `1`. -/
noncomputable abbrev signedProp : SiteModel where
  dim := 0
  K := 2
  space := Set.univ
  prop := fun _ => ![2, -1]
  omega := fun _ _ => 1

/-- Proportions summing to `1` with a negative ratio: not admissible. -/
example : ¬ negRatio.IsAdmissible :=
  fun h => by have := (h Fin.elim0 trivial).2.2 0; norm_num at this

/-- Nonnegative ratios with a proportion `1/2` in total: not admissible. -/
example : ¬ halfProp.IsAdmissible :=
  fun h => by have := (h Fin.elim0 trivial).2.1; norm_num at this

/-- Proportions `2, -1` summing to `1` with nonnegative ratios: not admissible. -/
example : ¬ signedProp.IsAdmissible :=
  fun h => by have := (h Fin.elim0 trivial).1 1; norm_num at this

/-- M0 is admissible, by unfolding. -/
example : m0.IsAdmissible := fun θ hθ => ⟨fun _ => zero_le_one, by simp, fun _ => le_of_lt hθ⟩

/-- M2a with `p₂ = 1/2` and `ω₂ = 3` has a positively selected class. -/
example : m2a.HasPositiveSelection ![1 / 4, 1 / 4, 1 / 2, 3] :=
  ⟨(2 : Fin 3), by norm_num, by norm_num⟩

/-- M2a with `p₂ = 0` has none, although its class `2` has `ω₂ = 3`. -/
example : ¬ m2a.HasPositiveSelection ![1 / 4, 3 / 4, 1 / 2, 3] := by
  rintro ⟨k, hp, hk⟩
  fin_cases k
  · norm_num at hk
  · norm_num at hk
  · norm_num at hp

/-- M1a with `p₀ = 1/2` has a class of positive proportion but no ratio greater than `1`. -/
example : ¬ m1a.HasPositiveSelection ![1 / 2, 1 / 2] := by
  rintro ⟨k, -, hk⟩
  fin_cases k
  · norm_num at hk
  · norm_num at hk

/-- M1a against M2a is a chi-square test with `2` degrees of freedom. -/
example {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (D : CodonModelData Lf ι α)
    {n : ℕ} (X : Fin n → Lf → ι) (a : ℝ) :
    LRTRejects m1a m2a D X a ↔ ChiSquareLRTRejects 2 a (m1a.maxLogLik D X) (m2a.maxLogLik D X) :=
  Iff.rfl

/-- M7 against M8 is a chi-square test with `2` degrees of freedom. -/
example {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (D : CodonModelData Lf ι α)
    {n : ℕ} (X : Fin n → Lf → ι) (a : ℝ) :
    LRTRejects (m7 10) (m8 10) D X a ↔
      ChiSquareLRTRejects 2 a ((m7 10).maxLogLik D X) ((m8 10).maxLogLik D X) :=
  Iff.rfl

/-- On one-leaf data M2a does not improve on M1a, so the test does not reject at `5%`. -/
example : ¬ LRTRejects m1a m2a leafData ![fun _ => 0] (5 / 100) := by
  change ¬ ChiSquareLRTRejects 2 _ _ _
  rw [ChiSquareLRTRejects, lrtStatistic, m1a_maxLogLik_leaf, m2a_maxLogLik_leaf]
  linarith [chiSquareCriticalValue_two_five_percent.1]

/-- A null model with no free parameter whose class proportion is `1/1000`. -/
noncomputable abbrev weakNull : SiteModel where
  dim := 0
  K := 1
  space := Set.univ
  prop := fun _ _ => 1 / 1000
  omega := fun _ _ => 1

/-- An alternative with `2` free parameters and class proportion `1`. -/
noncomputable abbrev fullAlt : SiteModel where
  dim := 2
  K := 1
  space := Set.univ
  prop := fun _ _ => 1
  omega := fun _ _ => 1

/-- `2Δℓ = 2 log 1000 > 5.995` with `2` degrees of freedom: the test rejects at `5%`. -/
example : LRTRejects weakNull fullAlt leafData ![fun _ => 1] (5 / 100) := by
  have h0 : weakNull.maxLogLik leafData ![fun _ => 1] = log (1 / 1000 * (3 / 4)) := by
    have h : (fun θ => weakNull.logLik leafData θ ![fun _ => 1]) =
        fun _ => log (1 / 1000 * (3 / 4)) := by
      funext θ
      simp [weakNull, SiteModel.logLik, mixtureLogLik, mixtureLik, leafData_siteLik]
    rw [SiteModel.maxLogLik, h, Set.Nonempty.image_const ⟨Fin.elim0, trivial⟩, csSup_singleton]
  have h1 : fullAlt.maxLogLik leafData ![fun _ => 1] = log (3 / 4) := by
    have h : (fun θ => fullAlt.logLik leafData θ ![fun _ => 1]) = fun _ => log (3 / 4) := by
      funext θ
      simp [fullAlt, SiteModel.logLik, mixtureLogLik, mixtureLik, leafData_siteLik]
    rw [SiteModel.maxLogLik, h, Set.Nonempty.image_const ⟨0, trivial⟩, csSup_singleton]
  change ChiSquareLRTRejects 2 _ _ _
  rw [ChiSquareLRTRejects, lrtStatistic, h0, h1,
    log_mul (by norm_num) (by norm_num), one_div, log_inv]
  have : (6 : ℝ) < log 1000 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := exp_one_lt_d9
    calc exp 6 = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 6 := by gcongr
      _ < 1000 := by norm_num
  linarith [chiSquareCriticalValue_two_five_percent.2]

/-- M0 contains `ω = 2` and excludes `ω = 0`. -/
example : ![2] ∈ m0.space ∧ ![0] ∉ m0.space := ⟨by norm_num, by norm_num⟩

/-- M1a contains `(1/2, 1/2)` and excludes `ω₀ = 1`. -/
example : ![1 / 2, 1 / 2] ∈ m1a.space ∧ ![1 / 2, 1] ∉ m1a.space := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨-, -, -, h⟩
  norm_num at h

/-- M2a contains `(1/4, 1/4, 1/2, 3)` and excludes `ω₂ = 1`. -/
example : ![1 / 4, 1 / 4, 1 / 2, 3] ∈ m2a.space ∧ ![1 / 4, 1 / 4, 1 / 2, 1] ∉ m2a.space := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨-, -, -, -, -, h⟩
  norm_num at h

/-- M7 contains `(1, 2)` and excludes `p = 0`. -/
example : ![1, 2] ∈ (m7 10).space ∧ ![0, 2] ∉ (m7 10).space := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨h, -⟩
  norm_num at h

/-- M8 contains `(1/2, 1, 2, 3)` and excludes `ω_s = 1`; it has `11` classes when `K = 10`. -/
example : ![1 / 2, 1, 2, 3] ∈ (m8 10).space ∧ ![1 / 2, 1, 2, 1] ∉ (m8 10).space ∧
    (m8 10).K = 11 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, rfl⟩
  rintro ⟨-, -, -, -, h⟩
  norm_num at h

/-- The numbers of free parameters: `1`, `2`, `4`, `2`, `4`. -/
example : m0.dim = 1 ∧ m1a.dim = 2 ∧ m2a.dim = 4 ∧ (m7 10).dim = 2 ∧ (m8 10).dim = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A vanishing codon frequency is admissible. -/
example : ({ leafData with freq := ![0, 1] } :
    CodonModelData Unit (Fin 2) (Fin 2)).IsAdmissible := by
  refine ⟨trivial, fun i => ?_, by simp [Fin.sum_univ_two], by norm_num [leafData]⟩
  fin_cases i <;> simp

/-- The transition/transversion ratio `κ = 0` is admissible. -/
example : ({ leafData with κ := 0 } : CodonModelData Unit (Fin 2) (Fin 2)).IsAdmissible := by
  refine ⟨trivial, fun i => ?_, by simp [leafData, Fin.sum_univ_two]; norm_num, by norm_num⟩
  fin_cases i <;> norm_num [leafData]

/-- M1a contains the end points `p₀ = 0` and `p₀ = 1` and excludes `ω₀ = 0`. -/
example : ![0, 1 / 2] ∈ m1a.space ∧ ![1, 1 / 2] ∈ m1a.space ∧ ![1 / 2, 0] ∉ m1a.space := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨-, -, h, -⟩
  norm_num at h

/-- M2a contains `p₀ = p₁ = 0` and `p₂ = 0`, and excludes `ω₀ = 0`, `ω₀ = 1` and
`p₀ + p₁ > 1`. -/
example : ![0, 0, 1 / 2, 3] ∈ m2a.space ∧ ![1 / 4, 3 / 4, 1 / 2, 3] ∈ m2a.space ∧
    ![1 / 4, 1 / 4, 0, 3] ∉ m2a.space ∧ ![1 / 4, 1 / 4, 1, 3] ∉ m2a.space ∧
    ![3 / 4, 1 / 2, 1 / 2, 3] ∉ m2a.space := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨-, -, -, h, -, -⟩
    norm_num at h
  · rintro ⟨-, -, -, -, h, -⟩
    norm_num at h
  · rintro ⟨-, -, h, -, -, -⟩
    norm_num at h

/-- M7 excludes `q = 0`. -/
example : ![1, 0] ∉ (m7 10).space := by
  rintro ⟨-, h⟩
  norm_num at h

/-- M8 contains the end points `p₀ = 0` and `p₀ = 1` and excludes `p = 0` and `q = 0`. -/
example : ![0, 1, 2, 3] ∈ (m8 10).space ∧ ![1, 1, 2, 3] ∈ (m8 10).space ∧
    ![1 / 2, 0, 2, 3] ∉ (m8 10).space ∧ ![1 / 2, 1, 0, 3] ∉ (m8 10).space := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨-, -, h, -, -⟩
    norm_num at h
  · rintro ⟨-, -, -, h, -⟩
    norm_num at h

end DomainsTest.Biology.Phylogenetics.SiteModelLRT

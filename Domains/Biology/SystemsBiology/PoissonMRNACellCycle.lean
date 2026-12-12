/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ThinningImmigration
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counts in a cell lineage with replication and division

The count transition uses the binomial survivors and independent Poisson immigrants of each
constant-rate immigration–death phase. Replication switches the rate and division samples a
daughter by binomial thinning. Stationarity is imposed on a probability *measure*, not on a
parameter or a family already assumed to be Poisson.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal unitInterval ProbabilityTheory

namespace SystemsBiology

/-- A cell cycle with transcription rate `λ ≥ 0` per copy, independent per-mRNA degradation rate
`σ > 0`, replication at `R`, and division at `D`, where `0 < R < D`. The rates and times are
nonnegative real numbers. There is one copy before replication and two afterwards.

Sources: Cloez et al., *Probabilistic and Piecewise Deterministic models in Biology*, §4.1,
https://doi.org/10.1051/proc/201760225. -/
structure ReplicatingCellCycle where
  /-- Transcription events per unit time for each copy, nonnegative.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  transcription : ℝ≥0
  /-- Per-mRNA degradation rate, measured per unit time.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  degradation : ℝ≥0
  /-- Degradation is strictly positive, so its reciprocal is the mean lifetime.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  degradation_pos : 0 < degradation
  /-- Deterministic time since birth when the gene is replicated.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  replication : ℝ≥0
  /-- Deterministic time from birth to the next division.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  division : ℝ≥0
  /-- The replication event is strictly after birth.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  replication_pos : 0 < replication
  /-- The replication event is strictly before division.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  replication_lt_division : replication < division

namespace ReplicatingCellCycle

private noncomputable def survival (c : ReplicatingCellCycle) (t : ℝ≥0) : I :=
  ⟨exp (-(t * c.degradation : ℝ)), (exp_pos _).le, exp_le_one_iff.mpr (by positivity)⟩

private noncomputable def recruits (c : ReplicatingCellCycle) (k t : ℝ≥0) : ℝ≥0 :=
  k / c.degradation * (unitInterval.toNNReal (unitInterval.symm (survival c t)))

private noncomputable def phase (c : ReplicatingCellCycle) (k t : ℝ≥0) (μ : Measure ℕ) :=
  thinPoissonImmigration (survival c t) (recruits c k t) μ

/-- From any birth count law `μ`, first run an immigration–death transition at transcription rate
`λ` for `min(s,R)`, then at rate `2λ` for `(s-R)₊`. In a phase of duration `t ≥ 0` at rate `k`,
old mRNAs survive independently with probability `exp(-σt)`, and the independent new survivors
are Poisson of mean `(k/σ)(1-exp(-σt))`. Here `λ ≥ 0`, `σ > 0`, `0 < R < D`; an age `s = D`
denotes the instant just before division. The definition extends to all nonnegative `s` without
inserting a division.

Sources: Cloez et al., §4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
noncomputable def mrnaLaw (c : ReplicatingCellCycle) (s : ℝ≥0) (μ : Measure ℕ) : Measure ℕ :=
  phase c (2*c.transcription) (s-c.replication)
    (phase c c.transcription (min s c.replication) μ)

private noncomputable def half : I := ⟨1/2, by norm_num, by norm_num⟩

/-- The newborn-to-newborn count transition: after the two transcription phases of a cycle
(`λ ≥ 0`, `σ > 0`, `0 < R < D`), independently retain each predivision mRNA with probability
one half in the followed daughter. The input `μ` is the birth count measure.

Sources: Cloez et al., §4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
noncomputable def daughterLaw (c : ReplicatingCellCycle) (μ : Measure ℕ) : Measure ℕ :=
  binomialThinning half (c.mrnaLaw c.division μ)

private noncomputable def arrivals (c : ReplicatingCellCycle) (s : ℝ≥0) : ℝ≥0 :=
  recruits c c.transcription s + recruits c c.transcription (s-c.replication)

private theorem survival_split (c : ReplicatingCellCycle) (s : ℝ≥0) :
    survival c (s-c.replication) * survival c (min s c.replication) = survival c s := by
  apply Subtype.ext
  change exp (-((↑(s-c.replication) : ℝ) * c.degradation)) *
    exp (-((↑(min s c.replication) : ℝ) * c.degradation)) = exp (-(s*c.degradation : ℝ))
  rw [← exp_add]
  congr 1
  rcases le_total s c.replication with h | h
  · simp [min_eq_left h, tsub_eq_zero_of_le h]
  · rw [min_eq_right h, NNReal.coe_sub h]
    ring

private theorem law_eq (c : ReplicatingCellCycle) (s : ℝ≥0) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] :
    c.mrnaLaw s μ = thinPoissonImmigration (survival c s) (arrivals c s) μ := by
  rw [mrnaLaw, phase, phase, thinPoissonImmigration_comp, survival_split]
  congr 1
  apply NNReal.eq
  have he := congrArg ((↑) : I → ℝ) (survival_split c s)
  change (survival c (s-c.replication) : ℝ) * (survival c (min s c.replication) : ℝ) =
    (survival c s : ℝ) at he
  simp only [arrivals, recruits, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_ofNat, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  rw [← he]
  ring

private theorem daughter_eq (c : ReplicatingCellCycle) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    c.daughterLaw μ = thinPoissonImmigration (half * survival c c.division)
      (unitInterval.toNNReal half * arrivals c c.division) μ := by
  rw [daughterLaw, law_eq, ← add_zero (unitInterval.toNNReal half * _), ← thinPoissonImmigration_comp]
  unfold thinPoissonImmigration
  rw [poissonMeasure_zero]
  unfold binomialThinning
  simp

private noncomputable def newborn (c : ReplicatingCellCycle) : ℝ≥0 :=
  arrivals c c.division / (2 - (unitInterval.toNNReal (survival c c.division)))

private theorem coe_newborn (c : ReplicatingCellCycle) : (newborn c : ℝ) =
    (arrivals c c.division : ℝ) / (2 - (survival c c.division : ℝ)) := by
  have hp : (unitInterval.toNNReal (survival c c.division)) ≤ 2 := by
    change ((survival c c.division : I) : ℝ) ≤ (2 : ℝ)
    linarith [(survival c c.division).2.2]
  rw [newborn, NNReal.coe_div, NNReal.coe_sub hp, NNReal.coe_ofNat, unitInterval.coe_toNNReal]

private theorem newborn_fixed (c : ReplicatingCellCycle) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    c.daughterLaw μ = μ ↔ μ = poissonMeasure (newborn c) := by
  rw [daughter_eq]
  apply thinPoissonImmigration_fixed_iff
  · change 1 / 2 * (survival c c.division : ℝ) < 1
    linarith [(survival c c.division).2.2]
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, unitInterval.coe_toNNReal,
      unitInterval.coe_toNNReal, coe_newborn]
    change 1/2 * (survival c c.division : ℝ) * _ + 1/2 * _ = _
    have h : 0 < 2 - (survival c c.division : ℝ) := by linarith [(survival c c.division).2.2]
    field_simp <;> ring

/-- The real-valued equilibrium mRNA mean at nonnegative age `s`, with per-copy rate `λ ≥ 0`,
degradation `σ > 0` and times `0 < R < D`: `(λ/σ)(1-exp(-(s+D-R)σ)/(2-exp(-Dσ))`
`+ 𝟙{s≥R}(1-exp(-(s-R)σ)))`. It is used up to the predivision endpoint `D`.

Sources: Cloez et al., §4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
noncomputable def mrnaMean (c : ReplicatingCellCycle) (s : ℝ≥0) : ℝ :=
  (c.transcription : ℝ) / c.degradation *
    (1 - exp (-(((s : ℝ) + c.division - c.replication) * c.degradation)) /
      (2 - exp (-((c.division : ℝ) * c.degradation))) +
      if c.replication ≤ s then 1 - exp (-(((s : ℝ) - c.replication) * c.degradation)) else 0)

private theorem parameter_eq (c : ReplicatingCellCycle) (s : ℝ≥0) :
    (((unitInterval.toNNReal (survival c s)) * newborn c + arrivals c s : ℝ≥0) : ℝ) =
      c.mrnaMean s := by
  have he (t : ℝ≥0) : (survival c t : ℝ) = exp (-((t : ℝ) * c.degradation)) := rfl
  have hd := c.replication_lt_division.le
  have hv : exp (-(((s : ℝ) + c.division - c.replication) * c.degradation)) =
      exp (-((s : ℝ) * c.degradation)) *
        exp (-(((c.division : ℝ) - c.replication) * c.degradation)) := by
    rw [← exp_add]; congr 1; ring
  have den : 0 < 2 - exp (-((c.division : ℝ)*c.degradation)) := by
    rw [← he]; linarith [(survival c c.division).2.2]
  simp only [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal, coe_newborn, arrivals,
    recruits, NNReal.coe_div, unitInterval.coe_symm_eq, mrnaMean, he, NNReal.coe_sub hd, hv]
  by_cases h : c.replication ≤ s
  · rw [if_pos h, NNReal.coe_sub h]
    field_simp <;> ring
  · simp only [if_neg h, tsub_eq_zero_of_le (le_of_not_ge h), NNReal.coe_zero, zero_mul,
      neg_zero, exp_zero]
    field_simp <;> ring

/-- **Poisson mRNA number across the cell cycle.** For per-copy transcription `λ ≥ 0`,
independent degradation `σ > 0` and `0 < R < D`, there exists a unique invariant newborn count
probability law. For *any* birth probability law `μ` invariant under fair binomial partition at
`D`, the count law at every `0 ≤ s < D` is Poisson with the parameter in Proposition 4.1.
The parameter is nonnegative and is the actual expectation of the count.

Sources: Cloez et al., *Probabilistic and Piecewise Deterministic models in Biology*, §4.1,
Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
theorem equilibrium_mrna (c : ReplicatingCellCycle) :
    (∃! ν : Measure ℕ, IsProbabilityMeasure ν ∧ c.daughterLaw ν = ν) ∧
    ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ], c.daughterLaw μ = μ →
      ∀ s : Ico (0 : ℝ≥0) c.division, 0 ≤ c.mrnaMean s ∧
        c.mrnaLaw s μ = poissonMeasure (c.mrnaMean s).toNNReal ∧
        (∫ n, (n : ℝ) ∂c.mrnaLaw s μ) = c.mrnaMean s := by
  constructor
  · refine ⟨poissonMeasure (newborn c), ⟨inferInstance, (newborn_fixed c _).2 rfl⟩, ?_⟩
    rintro ν ⟨hν, hfix⟩
    exact (newborn_fixed c ν).1 hfix
  · intro μ _ hμ s
    rw [(newborn_fixed c μ).1 hμ, law_eq, thinPoissonImmigration_poissonMeasure]
    have hp := parameter_eq c s
    have hn : 0 ≤ c.mrnaMean s := hp ▸ NNReal.coe_nonneg _
    have he := congrArg Real.toNNReal hp
    rw [Real.toNNReal_coe] at he
    rw [he, integral_natCast_poissonMeasure, Real.toNNReal_of_nonneg hn]
    exact ⟨hn, rfl, rfl⟩

end ReplicatingCellCycle
end SystemsBiology

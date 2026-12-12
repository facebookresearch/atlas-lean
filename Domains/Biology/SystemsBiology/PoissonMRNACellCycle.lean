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

private theorem mean_before (c : ReplicatingCellCycle) {t : ℝ} (ht : 0 ≤ t)
    (htR : t < c.replication) : c.mrnaMean t.toNNReal =
      c.transcription / (c.degradation : ℝ) +
        (c.mrnaMean 0 - c.transcription / (c.degradation : ℝ)) * exp (-(t*c.degradation)) := by
  have ht' : t.toNNReal < c.replication := by
    change (t.toNNReal : ℝ) < (c.replication : ℝ)
    rwa [Real.coe_toNNReal t ht]
  have he : exp (-((t + c.division - c.replication) * c.degradation)) =
      exp (-(((c.division : ℝ) - c.replication)*c.degradation)) * exp (-(t*c.degradation)) := by
    rw [← exp_add]; congr 1; ring
  simp only [mrnaMean, if_neg ht'.not_ge, if_neg c.replication_pos.not_ge, NNReal.coe_zero,
    zero_add, Real.coe_toNNReal _ ht, he, add_zero]
  ring

private theorem same_increment {f g f' : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ t ∈ Icc 0 s, HasDerivWithinAt f (f' t) (Icc 0 s) t)
    (hg : ∀ t ∈ Icc 0 s, HasDerivWithinAt g (f' t) (Icc 0 s) t) :
    f s - f 0 = g s - g 0 := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 s) :
      HasDerivWithinAt (fun t => f t-g t) 0 (Icc 0 s) t := by
    simpa only [sub_self] using (hf t ht).sub (hg t ht)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hh
    (fun t _ => (norm_zero : ‖(0:ℝ)‖ = 0).le) s (right_mem_Icc.mpr hs)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  linarith

private theorem protein_balances {k g b x₀ s : ℝ} (hg : 0 < g) (hs : 0 ≤ s)
    (p C V : ℝ → ℝ) :
    let q := fun t : ℝ => exp (-(t*g))
    let x := fun t : ℝ => b + (x₀-b)*q t
    let d := fun t : ℝ => (1-q t)/g
    (∀ t ∈ Icc 0 s, HasDerivWithinAt p (k*x t) (Icc 0 s) t) →
    (∀ t ∈ Icc 0 s, HasDerivWithinAt C (k*x t-g*C t) (Icc 0 s) t) →
    (∀ t ∈ Icc 0 s, HasDerivWithinAt V (k*x t+2*k*C t) (Icc 0 s) t) →
    p s = p 0 + k*(b*s+(x₀-b)*d s) ∧
    V s = V 0 + k*(b*s+(x₀-b)*d s) + 2*k*(C 0*d s +
      k*(b*(s-d s)/g + (x₀-b)*(d s-s*q s)/g)) := by
  intro q x d hp hC hV
  have hq (t : ℝ) : HasDerivAt q (-g*q t) t := by
    convert (((hasDerivAt_id t).mul_const g).neg.exp) using 1 <;> simp [q] <;> ring
  have hd (t : ℝ) : HasDerivAt d (q t) t := by
    refine (((hq t).const_sub 1).div_const g).congr_deriv ?_
    field_simp
  let A (t : ℝ) := k * (b*t + (x₀-b)*d t)
  have hA (t : ℝ) : HasDerivAt A (k*x t) t := by
    refine ((((hasDerivAt_id t).const_mul b).add ((hd t).const_mul (x₀-b))).const_mul k).congr_deriv ?_
    simp [x]
  let B (t : ℝ) := C 0*q t + k*(b*d t + (x₀-b)*(t*q t))
  have hB (t : ℝ) : HasDerivAt B (k*x t - g*B t) t := by
    refine (((hq t).const_mul (C 0)).add ((((hd t).const_mul b).add
      (((hasDerivAt_id t).mul (hq t)).const_mul (x₀-b))).const_mul k)).congr_deriv ?_
    simp only [x, B, d, id_eq]
    field_simp <;> ring
  have heq (t : ℝ) (ht : t ∈ Icc 0 s) : C t = B t := by
    have hder (u : ℝ) (hu : u ∈ Icc 0 t) :
        HasDerivWithinAt (fun v => (C v-B v)/q v) 0 (Icc 0 t) u := by
      have hsub : Icc (0:ℝ) t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
      refine ((((hC u (hsub hu)).mono hsub).sub (hB u).hasDerivWithinAt).div
        (hq u).hasDerivWithinAt (exp_ne_zero _)).congr_deriv ?_
      ring
    have hh := same_increment (g := fun _ => (0:ℝ)) ht.1 hder
      (fun u _ => (hasDerivAt_const u (0:ℝ)).hasDerivWithinAt)
    simp [B, q, d] at hh
    exact hh
  let H (t : ℝ) := A t + 2*k*(C 0*d t + k*(b*(t-d t)/g + (x₀-b)*(d t-t*q t)/g))
  have hH (t : ℝ) : HasDerivAt H (k*x t+2*k*B t) t := by
    refine ((hA t).add ((((hd t).const_mul (C 0)).add
      ((((((hasDerivAt_id t).sub (hd t)).const_mul b).div_const g).add
        ((((hd t).sub ((hasDerivAt_id t).mul (hq t))).const_mul (x₀-b)).div_const g)).const_mul k)
      ).const_mul (2*k))).congr_deriv ?_
    simp only [B, d, id_eq]
    field_simp <;> ring
  have hm := same_increment hs hp (fun t _ => (hA t).hasDerivWithinAt)
  have hv := same_increment hs hV (fun t ht => by rw [heq t ht]; exact (hH t).hasDerivWithinAt)
  simp [A, H, d, q] at hm hv ⊢
  exact ⟨by linarith, by linarith⟩

end ReplicatingCellCycle
end SystemsBiology

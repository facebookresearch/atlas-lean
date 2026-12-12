/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.Binary
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Binary Bellman–Harris clones and their growth parameter -/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Domains.Biology.Demography.ClonalDominance

/-- A clone's chance of division into two cells, and the law of the lifetime of each cell.
Lifetimes are strictly positive and the division event at the end of a lifetime is independent
of its duration. A clone has no types or transitions within its descendants.

Source: Hyrien and Yanev, [PMC11161549, §§3.4, 3.5.2 and 5.1, equation (19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
structure CloneParameters where
  /-- Probability of binary division as opposed to death with no offspring. -/
  divide : ℝ
  /-- The division parameter is a probability. -/
  divide_mem : divide ∈ Icc 0 1
  /-- Lifetime law on the real line. -/
  lifetime : ProbabilityMeasure ℝ
  /-- The law assigns full measure to positive lifetimes. -/
  lifetime_pos : (lifetime : Measure ℝ) (Ioi 0) = 1

/-- The binary offspring law of a cell: either zero or two offspring.

Source: Hyrien and Yanev, [PMC11161549, §5.1, paragraph after (20)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def offspring (C : CloneParameters) : Measure ℕ :=
  MathlibExt.Probability.GaltonWatson.binaryOffspring C.divide

/-- The single-cell reproduction generating function, independent of the lifespan law.

Source: Hyrien and Yanev, [PMC11161549, §5.1, paragraph after (20)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
theorem offspring_pgf (C : CloneParameters) (s : ℝ) :
    MathlibExt.Probability.pgf id (offspring C) s = 1 - C.divide + C.divide * s ^ 2 :=
  MathlibExt.Probability.GaltonWatson.pgf_binaryOffspring C.divide_mem.1 C.divide_mem.2 s

/-- Mean size of generation `n` in the embedded genealogy, not the number alive at a fixed age.
It starts from one founder; its expected size is `(2p)^n` independently of lifespan durations.

Source: Hyrien and Yanev, [PMC11161549, equations (19) and (20) and the single-clone offspring pgf](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The generation identity specializes the existing Galton–Watson first-moment theorem. -/
theorem mean_generation (C : CloneParameters) (n : ℕ) :
    (∫⁻ k, (k : ℝ≥0∞) ∂(MathlibExt.Probability.GaltonWatson.law (offspring C) n)) =
      ENNReal.ofReal (2 * C.divide) ^ n := by
  let : IsProbabilityMeasure (offspring C) :=
    MathlibExt.Probability.GaltonWatson.binaryOffspring_isProbabilityMeasure
      C.divide_mem.1 C.divide_mem.2
  rw [MathlibExt.Probability.GaltonWatson.lintegral_law]
  rw [offspring, MathlibExt.Probability.GaltonWatson.mean_binaryOffspring]

/-- Ultimate extinction probability of the embedded binary genealogy. The explicit critical
branch avoids a totalized `0 / 0` or `1 / 0` computation at zero division probability.

Source: Hyrien and Yanev, [PMC11161549, §5.1, fixed-point definition after (20)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This is the smallest-root convention, not the inverted ratio printed after the fixed point. -/
noncomputable def extinctionProbability (p : ℝ) : ℝ :=
  if p ≤ 1 / 2 then 1 else (1 - p) / p

/-- The piecewise extinction formula agrees with the embedded Galton–Watson extinction law.

Source: Hyrien and Yanev, [PMC11161549, §5.1, fixed-point definition after (20)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The smallest-root formula follows from the existing binary-law results, including at `p=0`. -/
theorem extinctionProbability_eq (C : CloneParameters) : extinctionProbability C.divide =
    MathlibExt.Probability.GaltonWatson.extinctionProb (offspring C) := by
  unfold extinctionProbability offspring
  split_ifs with h
  · exact (MathlibExt.Probability.GaltonWatson.extinctionProb_binaryOffspring_of_le
      C.divide_mem.1 C.divide_mem.2 h).symm
  · exact (MathlibExt.Probability.GaltonWatson.extinctionProb_binaryOffspring_of_gt
      C.divide_mem.1 C.divide_mem.2 (lt_of_not_ge h)).symm

/-- Equation (19): the Laplace transform of the lifetime law, times the mean offspring
number, is one. Integrability keeps the equation in its intended transform domain.

Source: Hyrien and Yanev, [PMC11161549, §5.1, equation (19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
def IsGrowthRoot (C : CloneParameters) (a : ℝ) : Prop :=
  Integrable (fun x => Real.exp (-a * x)) (C.lifetime : Measure ℝ) ∧
    2 * C.divide * (∫ x, Real.exp (-a * x) ∂(C.lifetime : Measure ℝ)) = 1

/-- A finite root of equation (19) excludes zero division probability.

Source: Hyrien and Yanev, [PMC11161549, §5.1, equation (19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This endpoint restriction follows directly from the defining equation. -/
theorem growth_root_divide_pos {C : CloneParameters} {a : ℝ} (h : IsGrowthRoot C a) :
    0 < C.divide := by
  rcases lt_or_eq_of_le C.divide_mem.1 with hp | hp
  · exact hp
  · have he := h.2
    rw [← hp] at he
    norm_num at he

/-- The lifetime transform on its finite domain `a > −lam`, written as the Lebesgue
integral of `exp(-a*x)` against `lam * exp(-lam*x)` on the positive half-line. The algebraic
identity allows real `lam`; the exponential lifetime-density interpretation requires `0 < lam`.

Source: Hyrien and Yanev, [PMC11161549, §5.1, equations (19)–(20)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The transform is evaluated here using the integral of a decaying exponential. -/
theorem exponential_lifetime_transform {lam a : ℝ} (ha : -lam < a) :
    (∫ x in Ioi 0, Real.exp (-a * x) * (lam * Real.exp (-lam * x))) = lam / (lam + a) := by
  have he (x : ℝ) : Real.exp (-a * x) * (lam * Real.exp (-lam * x)) =
      lam * Real.exp (-(lam + a) * x) := by
    rw [← mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he, integral_const_mul]
  rw [integral_exp_mul_Ioi (by linarith : -(lam + a) < 0) 0, mul_zero, Real.exp_zero,
    neg_div_neg_eq, ← mul_div_assoc, mul_one]

/-- For positive division probability and exponential lifetimes, the unique finite-domain
solution of the growth equation is `(2p−1)lam`. At `p=0` the growth equation has no solution;
it is not valid to include the lower endpoint `−lam` as an integrable root.

Source: Hyrien and Yanev, [PMC11161549, §5.1, equations (19)–(20)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The equivalence is derived here on the finite transform domain. -/
theorem exponential_growth_root {p lam a : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    (-lam < a ∧
      2 * p * (∫ x in Ioi 0, Real.exp (-a * x) * (lam * Real.exp (-lam * x))) = 1) ↔
    a = (2 * p - 1) * lam := by
  constructor
  · rintro ⟨ha, h⟩
    rw [exponential_lifetime_transform ha] at h
    have hn : lam + a ≠ 0 := by linarith
    field_simp [hn] at h
    linarith
  · rintro rfl
    have ha : -lam < (2 * p - 1) * lam := by nlinarith [mul_pos hp hlam]
    refine ⟨ha, ?_⟩
    rw [exponential_lifetime_transform ha]
    have hn : lam + (2 * p - 1) * lam ≠ 0 := by linarith
    field_simp [hn]
    ring

/-- The mean census at age `t` for the exponential-lifetime specialization. Memorylessness
makes the birth and death rates `lam*p` and `lam*(1−p)`, so the census mean is
`exp((2p−1)*lam*t)`, rather than the embedded generation mean `(2p)^n`.

Source: Hyrien and Yanev, [PMC11161549, §5.1, exponential-lifetime case of (20)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This census identity is derived here by specializing the existing linear birth–death mean. -/
theorem exponential_age_mean {p lam t : ℝ} (hp : p ∈ Icc 0 1) (hlam : 0 < lam) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => (n : ℝ) *
      MathlibExt.Probability.LinearBirthDeath.prob (lam * p) (lam * (1 - p)) t n)
      (Real.exp ((2 * p - 1) * lam * t)) := by
  have hb := mul_nonneg hlam.le hp.1
  have hd := mul_nonneg hlam.le (sub_nonneg.mpr hp.2)
  have he : (lam * p - lam * (1 - p)) * t = (2 * p - 1) * lam * t := by ring
  rw [← he]
  exact MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob hb hd ht

/-- A realization of potential cells in the binary family tree. Paths are finite left/right
words. A cell is reached only if all its strict ancestor prefixes divide; unused marks have
no effect on any count.

Source: Hyrien and Yanev, [PMC11161549, §§3.4, 3.5.2 and 5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The prefix encoding represents the age-dependent branching genealogy. -/
abbrev Genealogy := (List Bool → ℝ) × (List Bool → ℕ)

/-- The birth age of a potential cell, summing lifetimes along its strict ancestor prefixes.
The root is born at age zero.

Source: Hyrien and Yanev, [PMC11161549, §3.4 branching mechanism](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This is the birth-time formula in the prefix encoding. -/
def birthAge (ξ : Genealogy) (v : List Bool) : ℝ :=
  ∑ j ∈ Finset.range v.length, ξ.1 (v.take j)

/-- The actual cells alive at age `t`. They must have been born and not yet reached their
lifetime endpoint; only paths through dividing ancestors count.

Source: Hyrien and Yanev, [PMC11161549, §§3.4 and 5.1, clone process](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This is the live population in the prefix encoding, with half-open life intervals. -/
def liveCells (ξ : Genealogy) (t : ℝ) : Set (List Bool) :=
  {v | (∀ j < v.length, ξ.2 (v.take j) = 2) ∧
    birthAge ξ v ≤ t ∧ t < birthAge ξ v + ξ.1 v}

/-- The size of the live population. A probabilistic model supplies nonexplosion to use
`ncard` as a count, rather than its default value on infinite sets.

Source: Hyrien and Yanev, [PMC11161549, §§3.4 and 5.1, clone process](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def liveCount (ξ : Genealogy) (t : ℝ) : ℕ := (liveCells ξ t).ncard

end Domains.Biology.Demography.ClonalDominance

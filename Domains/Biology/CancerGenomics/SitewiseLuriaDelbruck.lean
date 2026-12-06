/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import Domains.Biology.PopulationGenetics.LuriaDelbruck
public import MathlibExt.Probability.SampleEmpiricalMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Site-wise mutant cell counts in a Yule population

Cheek and Antal follow an exponentially growing cell population with point mutations at
finitely many genetic sites. Starting with one cell, cells divide independently at rate `1` (a
Yule process). Genomes are elements of `𝒢 = 𝒩^𝒮`, with nucleotides `𝒩 = {A, C, G, T}` and a
finite set `𝒮` of sites. At each division, independently over the sites `i ∈ 𝒮` and over the two
daughters, a daughter's nucleotide at site `i` equals its parent's with probability `1 - μ` and
equals each of the three other nucleotides with probability `μ / 3`. With `σₙ` the first time the
population has `n` cells, `B_i^{n,μ}` is the number of cells alive at time `σₙ` whose nucleotide at
site `i` differs from the initial cell's.

## The construction

* The population is the cell tree of `BirthDeathTumourTree` with one founder, division rate
  `b = 1` and death rate `d = 0`, under its noise law `noiseLaw 0`. The cell `(0, p)`, whose
  daughter choices `p` are listed from the most recent division backwards, lives `-ln U` for its
  uniform coordinate `U`, and at the end of its life it divides when its coordinate `V` is below
  `b / (b + d) = 1`.
* Nucleotides are labelled `0, 1, 2, 3` in `Fin 4` (`Nucleotide`). Every potential cell `p` and
  site `i` carry a shift `ξ p i ∈ Fin 4` with law `shiftPMF μ`, which gives `0` the mass `1 - μ`
  and each of `1, 2, 3` the mass `μ / 3`; under `shiftLaw` the shifts are independent over cells
  and sites. The genome of the daughter `x :: p` is the genome of its mother `p` plus
  `ξ (x :: p)` (`genome`). By `map_add_shiftPMF_apply`, given the mother's nucleotide `v`, the
  daughter's nucleotide is `v` with probability `1 - μ` and each other nucleotide with
  probability `μ / 3`.
* `yuleLaw S μ` is the product of the two laws, `hitTime n` is `σₙ`, and `mutantCount u n ω i` is
  `B_i^{n,μ}` for the initial genome `u`.

The Luria–Delbrück distribution `luriaDelbruck c` with parameter `c ≥ 0` has the compound
Poisson masses `ldPmf c n = ∑_{k ≤ n} e^{-c} c^k / k! · cloneProb^{*k}(n)` of
`MathlibExt.Biology.PopulationGenetics.LuriaDelbruck`, where `cloneProb j = 1 / (j (j + 1))` for
`j ≥ 1`. The site frequency spectrum of counts `b` at the sites `Fin s` is the empirical
distribution `(1/s) ∑_{i < s} δ_{b i}` (`siteFrequencySpectrum`).

## Conventions

The definitions are total. `hitTime n` is `0` when the population never has exactly `n` cells
(`sInf ∅ = 0`), and `mutantCount` is `0` when infinitely many cells qualify (`Set.ncard`).

## Main definitions

* `shiftPMF`, `shiftLaw`, `yuleLaw`: the mutation shifts and the law of the whole model.
* `hitTime n`: the first time `σₙ` the population has `n` cells.
* `genome`, `mutantCount`: genomes of cells and the mutant cell counts `B_i^{n,μ}`.
* `luriaDelbruck c`: the Luria–Delbrück distribution with parameter `c`.
* `siteFrequencySpectrum`: the empirical distribution of counts over the sites.

## Main results

* `map_add_shiftPMF_apply`: the law of a daughter's nucleotide given its mother's.
* `hasSum_luriaDelbruck_pgf`: the generating function `(1 - z)^{c (z⁻¹ - 1)}` of
  `luriaDelbruck c`, for `0 < z < 1`.
* `luriaDelbruck_zero`: `luriaDelbruck 0` is the Dirac mass at `0`.
* `mutantCount_ae_eq_zero`, `integral_mutantCount_zero`: for `μ = 0`, almost surely no cell is
  mutant at any site, so the counts have the law of independent `luriaDelbruck 0` counts.

## References

* D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
  arXiv:1905.12355v3 (2020), <https://arxiv.org/abs/1905.12355>: Section 2 (model), Section 3.1
  (the Luria–Delbrück distribution, equations (1) and (2)), Section 3.2 (Yule tree) and
  Section 3.3 (`σₙ` and `B_i^{n,μ}`, equation (3)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal ENNReal

namespace Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open MathlibExt.Biology.PopulationGenetics.LuriaDelbruck
open MathlibExt.Probability.SampleEmpiricalMeasure

/-- **Nucleotides.** The four nucleotides `A, C, G, T`, labelled `0, 1, 2, 3` in `Fin 4`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 2. -/
abbrev Nucleotide := Fin 4

/-- **Law of a mutation shift.** For a mutation probability `μ ∈ [0, 1]`, the law on `Fin 4`
giving `0` the mass `1 - μ` and each of `1, 2, 3` the mass `μ / 3`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 2. -/
noncomputable def shiftPMF (μ : I) : PMF Nucleotide :=
  PMF.ofFintype (fun k => if k = 0 then ENNReal.ofReal (1 - μ) else ENNReal.ofReal (μ / 3)) (by
    have h1 : (1 : Fin 4) ≠ 0 := by decide
    have h2 : (2 : Fin 4) ≠ 0 := by decide
    have h3 : (3 : Fin 4) ≠ 0 := by decide
    have hμ0 : (0 : ℝ) ≤ μ := μ.2.1
    have hμ1 : (μ : ℝ) ≤ 1 := μ.2.2
    simp only [Fin.sum_univ_four, h1, h2, h3, ↓reduceIte]
    have e : (1 - (μ : ℝ)) + μ / 3 + μ / 3 + μ / 3 = 1 := by ring
    calc _ = ENNReal.ofReal ((1 - (μ : ℝ)) + μ / 3 + μ / 3 + μ / 3) := by
          rw [ENNReal.ofReal_add (by linarith) (by linarith),
            ENNReal.ofReal_add (by linarith) (by linarith),
            ENNReal.ofReal_add (by linarith) (by linarith)]
      _ = 1 := by rw [e, ENNReal.ofReal_one])

/-- **Genome shifts.** A shift `ξ p i ∈ Fin 4` for every potential cell `p` of the founder `0`
of `BirthDeathTumourTree` (daughter choices listed from the most recent division backwards) and
every site `i ∈ S`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Sections 2 and 3.3. -/
abbrev GenomeShifts (S : Type*) := List Bool → S → Nucleotide

/-- **Law of the genome shifts.** Independent shifts with law `shiftPMF μ` at all potential
cells `p` and all sites `i ∈ S`: the product over `p` of the product over `i` of `shiftPMF μ`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 2. -/
noncomputable def shiftLaw (S : Type*) [Fintype S] (μ : I) : Measure (GenomeShifts S) :=
  Measure.infinitePi fun _ : List Bool => Measure.pi fun _ : S => (shiftPMF μ).toMeasure

instance (S : Type*) [Fintype S] (μ : I) : IsProbabilityMeasure (shiftLaw S μ) := by
  unfold shiftLaw
  infer_instance

/-- **Sample points.** A pair `(ω, ξ)` of the noise `ω` of `BirthDeathTumourTree` (lifetime and
division coordinates of all potential cells) and genome shifts `ξ`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Sections 3.2 and 3.3. -/
abbrev Sample (S : Type*) := Noise × GenomeShifts S

/-- **Law of the Yule population with site mutations.** The product of the noise law
`noiseLaw 0` of `BirthDeathTumourTree` and the shift law `shiftLaw S μ`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Sections 2 and 3.2. -/
noncomputable def yuleLaw (S : Type*) [Fintype S] (μ : I) : Measure (Sample S) :=
  (noiseLaw 0).prod (shiftLaw S μ)

instance (S : Type*) [Fintype S] (μ : I) : IsProbabilityMeasure (yuleLaw S μ) := by
  unfold yuleLaw
  infer_instance

/-- **First time with `n` cells.** `σₙ = inf {t ≥ 0 : Z(t) = n}`, where `Z(t) = popSize 1 1 0 t ω`
is the number of cells alive at time `t` in `BirthDeathTumourTree` with one founder, division
rate `1` and death rate `0`; when no such time exists the value is `sInf ∅ = 0`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.3. -/
noncomputable def hitTime (n : ℕ) (ω : Noise) : ℝ :=
  sInf {t | 0 ≤ t ∧ popSize 1 1 0 t ω = n}

/-- **Genome of a cell.** The genome of the potential cell `p` for the initial genome `u` and the
shifts `ξ`: `genome u ξ [] = u` and `genome u ξ (x :: p) = genome u ξ p + ξ (x :: p)`, with
sitewise addition in `Fin 4`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Sections 2 and 3.3. -/
def genome {S : Type*} (u : S → Nucleotide) (ξ : GenomeShifts S) : List Bool → S → Nucleotide
  | [] => u
  | x :: p => genome u ξ p + ξ (x :: p)

/-- **Mutant cell count at a site.** `B_i^{n,μ}` at the sample point `ω = (ω.1, ω.2)`: the number
of daughter-choice lists `p` such that the cell `(0, p)` is alive at time `hitTime n ω.1`
(`IsAlive 1 1 0`) and its nucleotide `genome u ω.2 p i` differs from `u i`; it is `0` when there
are infinitely many such `p`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.3, equation (3). -/
noncomputable def mutantCount {S : Type*} (u : S → Nucleotide) (n : ℕ) (ω : Sample S) (i : S) :
    ℕ :=
  {p : List Bool | IsAlive 1 1 0 ω.1 (hitTime n ω.1) (0, p) ∧ genome u ω.2 p i ≠ u i}.ncard

/-- **Luria–Delbrück masses sum to one.** For `c ≥ 0`, the masses `ENNReal.ofReal (ldPmf c n)`
sum to `1`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.1. -/
theorem hasSum_ofReal_ldPmf (c : ℝ≥0) : HasSum (fun n => ENNReal.ofReal (ldPmf c n)) 1 := by
  have hs := hasSum_ldPmf (m := (c : ℝ)) c.coe_nonneg
  have h := ENNReal.ofReal_tsum_of_nonneg (ldPmf_nonneg c.coe_nonneg) hs.summable
  rw [hs.tsum_eq, ENNReal.ofReal_one] at h
  have hsum : Summable fun n => ENNReal.ofReal (ldPmf c n) := CompleteLattice.summable
  convert hsum.hasSum

/-- **Luria–Delbrück mass function.** For `c ≥ 0`, the mass function on `ℕ` with the masses
`ldPmf c n = ∑_{k ≤ n} e^{-c} c^k / k! · cloneProb^{*k}(n)`, where `cloneProb j = 1 / (j (j + 1))`
for `j ≥ 1`, `cloneProb 0 = 0`, and `^{*k}` is the `k`-fold convolution power.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.1, equation (1). -/
noncomputable def luriaDelbruckPMF (c : ℝ≥0) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (ldPmf c n), hasSum_ofReal_ldPmf c⟩

/-- **Luria–Delbrück distribution.** For `c ≥ 0`, the probability measure
`(luriaDelbruckPMF c).toMeasure` on `ℕ`; its point masses are `ldPmf c n`
(`luriaDelbruck_singleton`).

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.1, equation (1). -/
noncomputable def luriaDelbruck (c : ℝ≥0) : ProbabilityMeasure ℕ :=
  ⟨(luriaDelbruckPMF c).toMeasure, PMF.toMeasure.isProbabilityMeasure _⟩

/-- **Site frequency spectrum.** For counts `b : Fin s → ℕ` at `s` sites, the empirical
distribution `sampleEmpiricalMeasure x s` of the sequence with `x k = b k` for `k < s` and
`x k = 0` for `k ≥ s`: for `s ≥ 1` the measure `(1/s) ∑_{i < s} δ_{b i}`
(`toMeasure_sampleEmpiricalMeasure`), and for `s = 0` the Dirac mass `δ₀`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 4. -/
noncomputable def siteFrequencySpectrum {s : ℕ} (b : Fin s → ℕ) : ProbabilityMeasure ℕ :=
  sampleEmpiricalMeasure (fun k => if h : k < s then b ⟨k, h⟩ else 0) s

/-- **Mass of a mutation shift.** `shiftPMF μ k` is `1 - μ` for `k = 0` and `μ / 3` otherwise.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 2. -/
theorem shiftPMF_apply (μ : I) (k : Nucleotide) :
    shiftPMF μ k = if k = 0 then ENNReal.ofReal (1 - μ) else ENNReal.ofReal (μ / 3) := by
  rw [shiftPMF, PMF.ofFintype_apply]

/-- **Nucleotide of a daughter.** For a mutation probability `μ ∈ [0, 1]`, if a mother's
nucleotide at a site is `v` and her daughter's is `v + ξ` with `ξ ∼ shiftPMF μ`, then the
daughter's nucleotide is `v` with probability `1 - μ` and each `ψ ≠ v` with probability `μ / 3`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 2. -/
theorem map_add_shiftPMF_apply (μ : I) (v ψ : Nucleotide) :
    (shiftPMF μ).map (fun ξ => v + ξ) ψ =
      if ψ = v then ENNReal.ofReal (1 - μ) else ENNReal.ofReal (μ / 3) := by
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (ψ - v)]
  · rw [show v + (ψ - v) = ψ by abel, shiftPMF_apply]
    by_cases h : ψ = v
    · subst h
      simp
    · simp [h, sub_eq_zero]
  · intro ξ _ hξ
    split_ifs with h
    · exact (hξ (by rw [h]; abel)).elim
    · rfl
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **Genome of the founder.** `genome u ξ [] = u`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.3. -/
@[simp] theorem genome_nil {S : Type*} (u : S → Nucleotide) (ξ : GenomeShifts S) :
    genome u ξ [] = u := rfl

/-- **Genome of a daughter.** `genome u ξ (x :: p) = genome u ξ p + ξ (x :: p)`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Sections 2 and 3.3. -/
@[simp] theorem genome_cons {S : Type*} (u : S → Nucleotide) (ξ : GenomeShifts S) (x : Bool)
    (p : List Bool) : genome u ξ (x :: p) = genome u ξ p + ξ (x :: p) := rfl

/-- **Point masses of the Luria–Delbrück distribution.** For `c ≥ 0`, `luriaDelbruck c` gives
`n` the mass `ldPmf c n`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.1. -/
theorem luriaDelbruck_singleton (c : ℝ≥0) (n : ℕ) :
    (luriaDelbruck c : Measure ℕ) {n} = ENNReal.ofReal (ldPmf c n) := by
  rw [luriaDelbruck, ProbabilityMeasure.coe_mk,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  rfl

/-- **Real point masses of the Luria–Delbrück distribution.** For `c ≥ 0`, the real mass of `n`
under `luriaDelbruck c` is `ldPmf c n`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.1. -/
theorem luriaDelbruck_real_singleton (c : ℝ≥0) (n : ℕ) :
    (luriaDelbruck c : Measure ℕ).real {n} = ldPmf c n := by
  rw [measureReal_def, luriaDelbruck_singleton,
    ENNReal.toReal_ofReal (ldPmf_nonneg c.coe_nonneg n)]

/-- **Generating function of the Luria–Delbrück distribution.** For `c ≥ 0` and `0 < z < 1`, the
masses `P[B = n]` of `B ∼ luriaDelbruck c` satisfy `∑ₙ P[B = n] zⁿ = (1 - z)^{c (z⁻¹ - 1)}`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.1, equation (2). -/
theorem hasSum_luriaDelbruck_pgf (c : ℝ≥0) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun n : ℕ => (luriaDelbruck c : Measure ℕ).real {n} * z ^ n)
      ((1 - z) ^ ((c : ℝ) * (z⁻¹ - 1))) := by
  have h := hasSum_ldPmf_mul_pow (m := (c : ℝ)) c.coe_nonneg hz0 hz1
  rw [exp_leaCoulson_eq_rpow (c : ℝ) hz0.ne' hz1] at h
  have e : (c : ℝ) * (1 - z) / z = (c : ℝ) * (z⁻¹ - 1) := by
    field_simp
  rw [e] at h
  simpa only [luriaDelbruck_real_singleton] using h

/-- **Luria–Delbrück distribution with parameter zero.** `luriaDelbruck 0` is the Dirac mass
at `0`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Section 3.1. -/
theorem luriaDelbruck_zero : (luriaDelbruck 0 : Measure ℕ) = Measure.dirac 0 := by
  refine Measure.ext_iff_singleton.2 fun n => ?_
  rw [luriaDelbruck_singleton, Measure.dirac_apply' _ (measurableSet_singleton n)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ldPmf_zero]
  · rw [ldPmf_recursion _ hn]
    simp [Set.indicator, hn.ne]

/-- Under a product of Dirac masses at `0` on a finite product, almost every point is `0`. -/
private lemma ae_eq_zero_pi_dirac {S α : Type*} [Fintype S] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Zero α] :
    ∀ᵐ y ∂(Measure.pi fun _ : S => Measure.dirac (0 : α)), y = 0 := by
  have h : ∀ i : S, ∀ᵐ y ∂(Measure.pi fun _ : S => Measure.dirac (0 : α)), y i = 0 := by
    intro i
    have hp := measurePreserving_eval (μ := fun _ : S => Measure.dirac (0 : α)) i
    have h0 : ∀ᵐ z ∂Measure.dirac (0 : α), z = 0 := by
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    rw [← hp.map_eq] at h0
    exact ae_of_ae_map hp.measurable.aemeasurable h0
  filter_upwards [ae_all_iff.2 h] with y hy
  exact funext hy

/-- **No mutant cells without mutation.** For a finite set `S` of sites, mutation probability
`μ = 0`, every initial genome `u` and every `n`, almost surely no cell is mutant at any site:
`mutantCount u n ω = 0` for almost every `ω` under `yuleLaw S 0`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Sections 2 and 3.3. -/
theorem mutantCount_ae_eq_zero {S : Type*} [Fintype S] (u : S → Nucleotide) (n : ℕ) :
    ∀ᵐ ω ∂yuleLaw S 0, mutantCount u n ω = 0 := by
  have hpure : (shiftPMF 0).toMeasure = Measure.dirac 0 := by
    have : shiftPMF 0 = PMF.pure 0 := by
      ext k
      rw [shiftPMF_apply, PMF.pure_apply]
      by_cases hk : k = 0 <;> simp [hk]
    rw [this, PMF.toMeasure_pure]
  have hcell : ∀ p : List Bool, ∀ᵐ ξ ∂shiftLaw S 0, ξ p = 0 := by
    intro p
    have hp := measurePreserving_eval_infinitePi
      (fun _ : List Bool => Measure.pi fun _ : S => (shiftPMF 0).toMeasure) p
    have h0 : ∀ᵐ y ∂(Measure.pi fun _ : S => (shiftPMF 0).toMeasure), y = 0 := by
      simpa only [hpure] using ae_eq_zero_pi_dirac (S := S) (α := Nucleotide)
    rw [← hp.map_eq] at h0
    exact ae_of_ae_map hp.measurable.aemeasurable h0
  have hshift : ∀ᵐ ξ ∂shiftLaw S 0, ∀ p, ξ p = 0 := ae_all_iff.2 hcell
  have hsnd : (yuleLaw S 0).map Prod.snd = shiftLaw S 0 := by
    rw [yuleLaw, Measure.map_snd_prod, measure_univ, one_smul]
  have hω : ∀ᵐ ω ∂yuleLaw S 0, ∀ p, ω.2 p = 0 :=
    ae_of_ae_map measurable_snd.aemeasurable (hsnd ▸ hshift)
  filter_upwards [hω] with ω hω
  have hg : ∀ p, genome u ω.2 p = u := by
    intro p
    induction p with
    | nil => rfl
    | cons x p ih => rw [genome_cons, ih, hω, add_zero]
  funext i
  simp [mutantCount, hg]

/-- **Mutation-free populations.** For a finite set `S` of sites, mutation probability `μ = 0`,
every initial genome `u`, every `n` and every function `f` of the counts,
`E[f(B^{n,0})] = ∫ f d(⊗_{i ∈ S} luriaDelbruck 0)`; both sides are `f 0`.

Source: D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*,
arXiv:1905.12355v3 (2020), Theorem 4.1, in the case `μ = 0`, `θ = 0`. -/
theorem integral_mutantCount_zero {S : Type*} [Fintype S] (u : S → Nucleotide) (n : ℕ)
    (f : (S → ℕ) → ℝ) :
    ∫ ω, f (mutantCount u n ω) ∂yuleLaw S 0 =
      ∫ b, f b ∂Measure.pi fun _ : S => (luriaDelbruck 0 : Measure ℕ) := by
  have h1 : ∫ ω, f (mutantCount u n ω) ∂yuleLaw S 0 = f 0 := by
    have hae : (fun ω => f (mutantCount u n ω)) =ᵐ[yuleLaw S 0] fun _ => f 0 :=
      (mutantCount_ae_eq_zero u n).mono fun ω hω => by simp only [hω]
    rw [integral_congr_ae hae, integral_const]
    simp
  have h2 : ∫ b, f b ∂(Measure.pi fun _ : S => (luriaDelbruck 0 : Measure ℕ)) = f 0 := by
    simp only [luriaDelbruck_zero]
    have hae : (fun b => f b) =ᵐ[Measure.pi fun _ : S => Measure.dirac (0 : ℕ)] fun _ => f 0 :=
      ae_eq_zero_pi_dirac.mono fun b hb => by simp only [hb]
    rw [integral_congr_ae hae, integral_const]
    simp
  rw [h1, h2]

end Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck

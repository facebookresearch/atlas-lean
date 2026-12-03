/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Founder event age from the decay of allele sharing

Reich, Thangaraj, Patterson, Price and Singh (2009) date the founder event of an endogamous group
from the genetic distance over which allele sharing between two of its members decays. In a group
founded by few individuals `g` generations ago, two members may carry haplotypes descended from
the same founder haplotype, each through `g` meioses, so that the two haplotypes are separated by
`2 g` meioses, `g` along each line of descent. In Haldane's model the crossovers of a meiosis form
a Poisson process of rate `1` per Morgan along the chromosome, independently of the other meioses.
The segment that the two haplotypes share around a focal site reaches the site `x` centimorgans
(cM) away, that is `x / 100` Morgans away, exactly when none of the `2 g` meioses has a crossover
in between, which happens with probability `e^{-2 g x / 100}`. So this probability decays as
`e^{-x / d}` with the decay length `d = 100 / (2 g)` cM, and a decay length `d` dates the founder
event to `g = 100 / (2 d)` generations ago.

The source measures `d` on the autocorrelation, as a function of genetic distance, of the number of
alleles that two members of the group share at each SNP (genotypes identical by descent at a site
differ by at most one allele), after subtracting the same quantity for pairs from different groups.
It fits `y = a + b e^{-2 D t}`, with `D` the distance in Morgans and `t` the number of generations
since the founder event, the factor `2` because a crossover can occur on either of the two
haplotypes compared, and it checks by simulation that the fit approximately recovers the age of a
founder event. In the Vysya the decay length is `0.461` cM, which dates the founder event to
`100 / (2 * 0.461)`, about `108`, generations ago. The theorem below states the relation between
`d` and `g` exactly for the probability that a shared segment extends, the decay that the fit
reads off allele sharing.

## Main results

* `ibd_decay_iff_founder_age`: if the crossovers of the `2 g` meioses form independent Poisson
  processes of rate `1` per Morgan, then the probability that none falls within `x` cM of the focal
  site is `e^{-x / d}` for every `x ≥ 0` if and only if `g = 100 / (2 d)`.

## Conventions

The crossover processes measure distance along the chromosome from the focal site, on a fixed
side, in Morgans, and the decay `e^{-x / d}` measures it in centimorgans, so the site `x` cM away
is at `x / 100` Morgans. Time is counted in generations, one meiosis per generation on each line of
descent.

## References

* D. Reich, K. Thangaraj, N. Patterson, A. L. Price and L. Singh, *Reconstructing Indian
  population history*, Nature 461 (2009), 489–494, legend of Figure 2 and Supplementary
  Figure S2.
* J. B. S. Haldane, *The combination of linkage values, and the calculation of distances
  between the loci of linked factors*, J. Genet. 8 (1919), 299–309.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace Domains.Biology.PopulationGenetics.FounderEventAge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- With finitely many independent Poisson processes of rate `1`, none has a point in `(0, t]`
-- with probability `e^{-n t}`, where `n` is the number of processes.
private theorem probReal_forall_eq_zero [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {N : ι → ℝ≥0 → Ω → ℕ} (hN : ∀ i, IsPoissonProcess (N i) 1 P)
    (hind : iIndepFun (fun i ω t ↦ N i t ω) P) (t : ℝ≥0) :
    P.real {ω | ∀ i, N i t ω = 0} = exp (-(Fintype.card ι * t)) := by
  -- The counts at `t` are independent.
  have hindt : iIndepFun (fun i ω ↦ N i t ω) P :=
    hind.comp (fun _ f ↦ f t) fun _ ↦ measurable_pi_apply t
  -- Each count at `t` vanishes with probability `e^{-t}`.
  have hzero (i : ι) : P {ω | N i t ω = 0} = ENNReal.ofReal (exp (-t)) := by
    have hae : {ω | N i t ω = 0} =ᵐ[P] {ω | N i t ω - N i 0 ω = 0} := by
      filter_upwards [(hN i).ae_zero] with ω hω
      simp [hω]
    rw [measure_congr hae]
    have h := ((hN i).hasLaw_sub (bot_le : (0 : ℝ≥0) ≤ t)).measure_eq (p := fun k : ℕ ↦ k = 0)
      MeasurableSet.of_discrete
    rw [Set.ofPred_eq_eq_singleton, poissonMeasure_singleton] at h
    simpa using h
  have hset : {ω | ∀ i, N i t ω = 0} = ⋂ i, {ω | N i t ω = 0} := by
    ext ω
    simp
  rw [hset, measureReal_def, hindt.meas_iInter (s := fun i ↦ {ω | N i t ω = 0})
    fun i ↦ ⟨{0}, MeasurableSet.of_discrete, rfl⟩]
  simp_rw [hzero]
  rw [Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (exp_pos _).le, ← exp_nat_mul]
  ring_nf

/-- **Founder event age from the decay of allele sharing.** Let `P` be a probability measure.
Consider two haplotypes, one from each of two members of a group founded `g` generations ago,
descended from the same founder haplotype through `g` meioses each, so that they are separated by
the `2 g` meioses `m = (j, k)`, the `k`-th of the `g` meioses on the line of descent to member
`j ∈ {0, 1}`. For each `m`, let `N m t` be the number of crossovers of meiosis `m` between a focal
site and the site `t` Morgans away from it on a fixed side. Suppose that each `N m` is a Poisson
process of rate `1` (Haldane's model: crossovers at rate `1` per Morgan, without interference) and
that the `2 g` processes are independent. The segment that the two haplotypes share around the
focal site reaches the site `x` centimorgans away exactly when no meiosis has a crossover in
between, the event `∀ m, N m (x / 100) = 0`. Then, for `d > 0`, the probability of this event is
`e^{-x / d}` for every `x ≥ 0` if and only if `g = 100 / (2 d)`. So for `g ≥ 1` it decays with the
decay length `d = 100 / (2 g)` cM, and a decay length `d` dates the founder event to
`g = 100 / (2 d)` generations ago.

Source: D. Reich, K. Thangaraj, N. Patterson, A. L. Price and L. Singh, "Reconstructing Indian
population history", *Nature* 461 (2009), 489–494, legend of Figure 2 and Supplementary Figure
S2, <https://doi.org/10.1038/nature08365> (PMC2842210). -/
theorem ibd_decay_iff_founder_age [IsProbabilityMeasure P] {g : ℕ}
    {N : Fin 2 × Fin g → ℝ≥0 → Ω → ℕ} (hN : ∀ m, IsPoissonProcess (N m) 1 P)
    (hind : iIndepFun (fun m ω t ↦ N m t ω) P) {d : ℝ} (hd : 0 < d) :
    (∀ x : ℝ≥0, P.real {ω | ∀ m, N m (x / 100) ω = 0} = exp (-(x : ℝ) / d)) ↔
      (g : ℝ) = 100 / (2 * d) := by
  simp only [probReal_forall_eq_zero hN hind, Fintype.card_prod, Fintype.card_fin, exp_eq_exp]
  constructor
  · intro h
    have h1 := h 1
    push_cast at h1
    field_simp at h1 ⊢
    linarith
  · intro hg x
    push_cast
    rw [hg]
    field_simp

end Domains.Biology.PopulationGenetics.FounderEventAge

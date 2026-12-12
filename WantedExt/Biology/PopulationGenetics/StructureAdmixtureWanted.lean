/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.StructureNoAdmixture

/-!
# STRUCTURE with admixture

The admixture model of STRUCTURE (Pritchard, Stephens and Donnelly 2000) reuses the frequency
vectors, ordered diploid observations, allele laws and Dirichlet frequency prior of
`Domains.Biology.PopulationGenetics.StructureNoAdmixture`. Each individual `i` carries an
ancestry vector `q i` in the simplex (`Ancestries`, `IsAncestry`), and each allele copy
`(i, l, a)`, with `a : Fin 2` indexing the two copies of the ordered genotype (`alleleCopy`), has
its own population of origin (`Origins`). Given the ancestry vectors the origins are independent
with law `q i` (`originLaw`, with point masses `originWeight`); given the origins and the
frequencies the allele copies are independent with law `p (z (i, l, a), l)` (`observationLaw`,
`likelihood`). The ancestry vectors have independent symmetric Dirichlet priors
(`ancestryPrior`), and `latentPrior` is the joint law of origins, frequencies and ancestry
vectors, written as a density against counting measure times the product prior. `modelLaw` adds
the observations and `posterior` is Bayes' posterior.

The Gibbs updates are the Dirichlet laws `frequencyDraw` and `ancestryDraw`, whose parameters add
the counts `originCount` and `ancestryCount`, and the independent per-copy origin laws
`originDraw`, proportional to `originWeights`.

## Main results

* `structure_admixture_gibbs` (wanted) states the model's marginals, the summed-out likelihood,
  that `posterior` is the conditional law given the observations, and the three full
  conditionals.

## References

* J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure using
  multilocus genotype data", Genetics 155 (2000), 945–959,
  https://doi.org/10.1093/genetics/155.2.945.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.StructureAdmixtureWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StructureNoAdmixtureWanted
  (Frequencies Observations IsSimplex alleleLaw frequencyPrior)
open scoped ENNReal

/-- Ancestry vectors: `q i k` is the proportion of individual `i`'s genome that originated in
population `k`. -/
abbrev Ancestries (N K : ℕ) := Fin N → Fin (K + 1) → ℝ

/-- Populations of origin of the allele copies: `z (i, l, a)` is the population of origin of
copy `a` of individual `i`'s genotype at locus `l`. -/
abbrev Origins (N K L : ℕ) := Fin N × Fin L × Fin 2 → Fin (K + 1)

/-- Each ancestry vector belongs to the closed simplex. -/
def IsAncestry {N K : ℕ} (q : Ancestries N K) : Prop :=
  (∀ i k, 0 ≤ q i k) ∧ (∀ i, ∑ k, q i k = 1)

/-- Copy `a` of the ordered genotype of individual `i` at locus `l`. -/
def alleleCopy {N L : ℕ} {J : Fin L → ℕ} (x : Observations N L J) (i : Fin N) (l : Fin L)
    (a : Fin 2) : Fin (J l + 1) :=
  if a = 0 then (x (i, l)).1 else (x (i, l)).2

/-- The probability `∏ q_{z(i,l,a)}⁽ⁱ⁾` of the origins `z` given the ancestry vectors `q`,
extended off the simplex by `ENNReal.ofReal`. -/
noncomputable def originWeight {N K L : ℕ} (z : Origins N K L) (q : Ancestries N K) : ℝ≥0∞ :=
  ∏ t, ENNReal.ofReal (q t.1 (z t))

/-- Given the ancestry vectors, the origins are independent and the origin of copy
`(i, l, a)` has law `q i`. -/
noncomputable def originLaw {N K L : ℕ} (q : Ancestries N K) (hq : IsAncestry q) :
    Measure (Origins N K L) :=
  Measure.pi fun t : Fin N × Fin L × Fin 2 => (alleleLaw (q t.1) (hq.1 t.1) (hq.2 t.1)).toMeasure

/-- Given the origins and the frequencies, the allele copies are independent and copy
`(i, l, a)` has law `p (z (i, l, a), l)`. -/
noncomputable def observationLaw {N K L : ℕ} {J : Fin L → ℕ} (z : Origins N K L)
    (p : Frequencies K L J) (hp : IsSimplex p) : Measure (Observations N L J) :=
  Measure.pi fun t : Fin N × Fin L =>
    (alleleLaw (p (z (t.1, t.2, 0), t.2)) (hp.1 _) (hp.2 _)).toMeasure.prod
      (alleleLaw (p (z (t.1, t.2, 1), t.2)) (hp.1 _) (hp.2 _)).toMeasure

/-- The probability `∏ p_{z(i,l,a) l x(i,l,a)}` of the observations `x` given the origins and
the frequencies, extended off the simplex by `ENNReal.ofReal`. -/
noncomputable def likelihood {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J)
    (z : Origins N K L) (p : Frequencies K L J) : ℝ≥0∞ :=
  ∏ t : Fin N × Fin L × Fin 2, ENNReal.ofReal (p (z t, t.2.1) (alleleCopy x t.1 t.2.1 t.2.2))

/-- Independent symmetric Dirichlet priors `D(α, …, α)` on the ancestry vectors. -/
noncomputable def ancestryPrior (N K : ℕ) (α : ℝ) : Measure (Ancestries N K) :=
  Measure.pi fun _ : Fin N => dirichletMeasure fun _ : Fin (K + 1) => α

/-- The joint law of origins, frequencies and ancestry vectors: frequencies and ancestry vectors
are independent with their Dirichlet priors, and given them the origins have probability
`originWeight`. -/
noncomputable def latentPrior (N K L : ℕ) (J : Fin L → ℕ)
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (α : ℝ) :
    Measure (Origins N K L × Frequencies K L J × Ancestries N K) :=
  ((Measure.count : Measure (Origins N K L)).prod
    ((frequencyPrior (K := K) lam).prod (ancestryPrior N K α))).withDensity
      fun s => originWeight s.1 s.2.2

/-- The joint law of origins, frequencies, ancestry vectors and observations: given the latent
state `s`, the observation `x` has probability `likelihood x s.1 s.2.1`. -/
noncomputable def modelLaw {N K L : ℕ} {J : Fin L → ℕ}
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (α : ℝ) :
    Measure ((Origins N K L × Frequencies K L J × Ancestries N K) × Observations N L J) :=
  Measure.sum fun x : Observations N L J =>
    ((latentPrior N K L J lam α).withDensity fun s => likelihood x s.1 s.2.1).map fun s => (s, x)

/-- Bayes' posterior of origins, frequencies and ancestry vectors, with its evidence normalizer
supplied by `cond`. -/
noncomputable def posterior {N K L : ℕ} {J : Fin L → ℕ}
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (α : ℝ) (x : Observations N L J) :
    Measure (Origins N K L × Frequencies K L J × Ancestries N K) :=
  cond ((latentPrior N K L J lam α).withDensity fun s => likelihood x s.1 s.2.1) Set.univ

/-- `n_{klj}`: the number of allele copies `(i, a)` at locus `l` that originated in population
`k` and carry allele `j`. -/
def originCount {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J) (z : Origins N K L)
    (k : Fin (K + 1)) (l : Fin L) (j : Fin (J l + 1)) : ℕ :=
  (Finset.univ.filter fun t : Fin N × Fin 2 =>
    z (t.1, l, t.2) = k ∧ alleleCopy x t.1 l t.2 = j).card

/-- `m_k⁽ⁱ⁾`: the number of allele copies `(l, a)` of individual `i` that originated in
population `k`. -/
def ancestryCount {N K L : ℕ} (z : Origins N K L) (i : Fin N) (k : Fin (K + 1)) : ℕ :=
  (Finset.univ.filter fun t : Fin L × Fin 2 => z (i, t.1, t.2) = k).card

/-- Independently for each population `k` and locus `l`, the Dirichlet law with parameters
`λ_{lj} + n_{klj}`. -/
noncomputable def frequencyDraw {N K L : ℕ} {J : Fin L → ℕ}
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (x : Observations N L J) (z : Origins N K L) :
    Measure (Frequencies K L J) :=
  Measure.pi fun t : Fin (K + 1) × Fin L =>
    dirichletMeasure fun j => lam t.2 j + originCount x z t.1 t.2 j

/-- Independently for each individual `i`, the Dirichlet law with parameters `α + m_k⁽ⁱ⁾`. -/
noncomputable def ancestryDraw {N K L : ℕ} (α : ℝ) (z : Origins N K L) :
    Measure (Ancestries N K) :=
  Measure.pi fun i : Fin N => dirichletMeasure fun k => α + ancestryCount z i k

/-- The unnormalized weight `q_k⁽ⁱ⁾ p_{k l x(i,l,a)}` of population `k` as the origin of copy
`(i, l, a)`. -/
noncomputable def originWeights {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J)
    (p : Frequencies K L J) (q : Ancestries N K) (t : Fin N × Fin L × Fin 2) (k : Fin (K + 1)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (q t.1 k) * ENNReal.ofReal (p (k, t.2.1) (alleleCopy x t.1 t.2.1 t.2.2))

/-- The normalized origin weights of one allele copy. At zero total weight use the uniform law,
providing a probability measure even away from the posterior's support. -/
noncomputable def copyOriginDraw {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J)
    (p : Frequencies K L J) (q : Ancestries N K) (t : Fin N × Fin L × Fin 2) :
    Measure (Fin (K + 1)) := by
  classical
  exact if (∑ k, originWeights x p q t k) = 0 then
    (PMF.uniformFintype (Fin (K + 1))).toMeasure
  else Measure.sum fun k : Fin (K + 1) =>
    (originWeights x p q t k / ∑ k', originWeights x p q t k') • Measure.dirac k

/-- The origin block draw: independent origins with the normalized weights. -/
noncomputable def originDraw {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J)
    (p : Frequencies K L J) (q : Ancestries N K) : Measure (Origins N K L) :=
  Measure.pi fun t => copyOriginDraw x p q t

/-- **STRUCTURE's admixture model and the full conditionals of its Gibbs sampler.** There are
`N` diploid individuals and `L` unlinked loci, `K + 1` populations, and `J l + 1` alleles at
locus `l`; `N` and `L` may be zero. Observations are ordered pairs of allele copies, copy `a` of
individual `i` at locus `l` being `alleleCopy x i l a` with `a : Fin 2`. The frequency vectors
`p (k, l)` have independent `D(λ_l)` priors with positive parameters, the ancestry vectors
`q i` independent `D(α, …, α)` priors with `α > 0` held fixed, and the two blocks are
independent.

Model. Given `q`, the origins of all allele copies are independent with
`Pr(z (i, l, a) = k) = q_k⁽ⁱ⁾`; given the origins `z` and the frequencies `p`, the allele
copies are independent with `Pr(x (i, l, a) = j) = p_{z(i,l,a) l j}`. The joint prior of
`(Z, P, Q)` is a probability measure whose `(P, Q)` marginal is the product prior and which is
carried by frequencies and ancestry vectors in the simplex. Summing out the origins, the
probability of the observations given `(P, Q)` is `∏_{i,l,a} ∑_k q_k⁽ⁱ⁾ p_{k l x(i,l,a)}`. The
joint law with the observations is a probability measure, the posterior is a probability measure,
and the posterior is the conditional law of `(Z, P, Q)` given the observations.

Full conditionals. (1)–(2) Every origin configuration `z` has positive posterior probability,
and given `X` and `Z = z` the frequencies and the ancestry vectors are independent, the
frequencies with independent laws `D(λ_{l1} + n_{kl1}, …, λ_{lJ_l} + n_{klJ_l})` over `(k, l)`
and the ancestry vectors with independent laws `D(α + m_1⁽ⁱ⁾, …, α + m_K⁽ⁱ⁾)` over `i`, where
`n_{klj}` counts the copies at locus `l` from population `k` carrying allele `j` and `m_k⁽ⁱ⁾`
the copies of individual `i` from population `k`. (3) Given `(X, P, Q)` the origins are
independent with `Pr(z (i, l, a) = k) = q_k⁽ⁱ⁾ p_{k l x(i,l,a)} / ∑_k' q_k'⁽ⁱ⁾ p_{k' l x(i,l,a)}`:
the posterior disintegrates over its `(P, Q)` marginal into `originDraw`, whose normalizers are
positive almost surely, and `originDraw` has these one-copy marginals wherever the normalizer is
nonzero (it uses an arbitrary uniform extension at zero total weight).

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure using
multilocus genotype data", Genetics 155 (2000), 945–959, https://doi.org/10.1093/genetics/155.2.945:
the model is Eqs. (4)–(7), the full conditionals are Eqs. (A6) and (A9)–(A12) of the Appendix
("Details of the MCMC algorithms", Algorithm A3), used in steps 1–2 of Algorithm 2. The source
also puts a uniform prior on `α` and updates it by a Metropolis–Hastings step (step 3 of
Algorithm 2); this statement holds `α` fixed. The source does not prove the summed-out
likelihood, the positivity clauses or the independence of the frequencies and the ancestry
vectors given `(X, Z)`, which its Algorithm A3 uses when it updates them independently. -/
theorem_wanted structure_admixture_gibbs (N K L : ℕ) (J : Fin L → ℕ)
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (hlam : ∀ l j, 0 < lam l j)
    (α : ℝ) (hα : 0 < α) (x : Observations N L J) :
    (∀ (q : Ancestries N K) (hq : IsAncestry q),
      (∀ z : Origins N K L, originLaw q hq {z} = originWeight z q) ∧
      ∀ (t : Fin N × Fin L × Fin 2) (k : Fin (K + 1)),
        (originLaw (L := L) q hq) {z | z t = k} = ENNReal.ofReal (q t.1 k)) ∧
    (∀ (z : Origins N K L) (p : Frequencies K L J) (hp : IsSimplex p),
      observationLaw z p hp {x} = likelihood x z p ∧
      ∀ (i : Fin N) (l : Fin L) (a : Fin 2) (j : Fin (J l + 1)),
        (observationLaw z p hp) {y | alleleCopy y i l a = j} =
          ENNReal.ofReal (p (z (i, l, a), l) j)) ∧
    IsProbabilityMeasure (latentPrior N K L J lam α) ∧
    (latentPrior N K L J lam α).map Prod.snd =
      (frequencyPrior (K := K) lam).prod (ancestryPrior N K α) ∧
    (∀ᵐ s ∂latentPrior N K L J lam α, IsSimplex s.2.1 ∧ IsAncestry s.2.2) ∧
    (∀ (p : Frequencies K L J) (hp : IsSimplex p) (q : Ancestries N K) (hq : IsAncestry q),
      ∑ z : Origins N K L, originLaw q hq {z} * observationLaw z p hp {x} =
        ∏ t : Fin N × Fin L × Fin 2,
          ENNReal.ofReal (∑ k, q t.1 k * p (k, t.2.1) (alleleCopy x t.1 t.2.1 t.2.2))) ∧
    IsProbabilityMeasure (modelLaw (N := N) (K := K) lam α) ∧
    IsProbabilityMeasure (posterior (K := K) lam α x) ∧
    posterior (K := K) lam α x =
      (cond (modelLaw (N := N) (K := K) lam α) {s | s.2 = x}).map Prod.fst ∧
    (∀ z : Origins N K L,
      0 < (posterior lam α x) {s | s.1 = z} ∧
      (cond (posterior lam α x) {s | s.1 = z}).map Prod.snd =
        (frequencyDraw lam x z).prod (ancestryDraw α z)) ∧
    posterior (K := K) lam α x = ((posterior (K := K) lam α x).map Prod.snd).bind
      (fun pq => (originDraw x pq.1 pq.2).map fun z => (z, pq)) ∧
    (∀ᵐ pq ∂(posterior (K := K) lam α x).map Prod.snd,
      ∀ t, 0 < ∑ k, originWeights x pq.1 pq.2 t k) ∧
    ∀ (p : Frequencies K L J) (q : Ancestries N K) (t : Fin N × Fin L × Fin 2),
      (∑ k, originWeights x p q t k) ≠ 0 → ∀ k : Fin (K + 1),
        (originDraw x p q) {z | z t = k} = originWeights x p q t k / ∑ k', originWeights x p q t k'

end WantedExt.Biology.PopulationGenetics.StructureAdmixtureWanted

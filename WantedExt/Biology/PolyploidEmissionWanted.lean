/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.AutotetraploidGameteWanted
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.PolyploidEmissionWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.AutotetraploidGameteWanted
open scoped unitInterval

/-- Correct calls have weight `1 - ε`; each of the other `K` dosages has weight `ε / K`. -/
noncomputable def dosageError (K : ℕ) (ε : ℝ) (d y : Fin (K + 1)) : ℝ :=
  if y = d then 1 - ε else ε / K

/-- Probability that a read shows allele 1 when the allele-2 dosage is `d'` out of `K` copies
and each read shows the other allele with probability `δ`:
`(1 - d' / K) * (1 - δ) + d' / K * δ`. -/
noncomputable def readProbability (K : ℕ) (δ : ℝ) (d' : Fin (K + 1)) : ℝ :=
  (1 - (d'.val : ℝ) / K) * (1 - δ) + (d'.val : ℝ) / K * δ

/-- Likelihood of `r₁` allele-1 reads and `r₂` allele-2 reads given the total depth `r₁ + r₂`:
the binomial mass `(r₁ + r₂).choose r₁ * q ^ r₁ * (1 - q) ^ r₂` with
`q = readProbability K δ d'`. -/
noncomputable def readLikelihood (K : ℕ) (δ : ℝ) (r₁ r₂ : ℕ)
    (d' : Fin (K + 1)) : ℝ :=
  ((r₁ + r₂).choose r₁ : ℝ) * readProbability K δ d' ^ r₁ *
    (1 - readProbability K δ d') ^ r₂

/-- Count allele-2 copies, preserving multiplicities of homolog origins. -/
def alleleDosage (K : ℕ) (a : Fin K → Bool) : Fin (K + 1) :=
  ⟨∑ i, if a i then 1 else 0, by
    have h : (∑ i : Fin K, if a i then 1 else 0) ≤ K := by
      calc
        _ ≤ ∑ _i : Fin K, 1 := Finset.sum_le_sum (fun i _ => by split <;> simp)
        _ = K := by simp
    omega⟩

/-- Four offspring alleles at marker `t`, from two phased tetraploid parents and two meioses.
The parent slots may contain the same phased genotype under selfing. -/
def tetraploidAlleles (n : ℕ) (t : Fin (n + 1))
    (G : Fin 2 → Fin 4 → Bool) (m : Meiosis n × Meiosis n) : Fin 4 → Bool :=
  let a := origins m.1.1 (m.1.2 t)
  let b := origins m.2.1 (m.2.2 t)
  ![G 0 a.1, G 0 a.2, G 1 b.1, G 1 b.2]

/-- Evaluate a likelihood at the dosage determined by phased genotypes and hidden origins. -/
def inheritedLikelihood {Genotype Hidden : Type*} (K : ℕ)
    (E : Fin (K + 1) → (Fin (K + 1) → ℝ) → ℝ)
    (alleles : Genotype → Hidden → Fin K → Bool) (G : Genotype) (s : Hidden)
    (L : Fin (K + 1) → ℝ) : ℝ :=
  E (alleleDosage K (alleles G s)) L

def EmissionConditions (K : ℕ) (ε δ : ℝ)
    (E : Fin (K + 1) → (Fin (K + 1) → ℝ) → ℝ) : Prop :=
  (∀ d : Fin (K + 1),
    (∀ y : Fin (K + 1),
      dosageError K ε d y =
        (1 - ε) * (if y = d then 1 else 0) +
          ε / K * (if y ≠ d then 1 else 0)) ∧
    (∀ y : Fin (K + 1), 0 ≤ dosageError K ε d y) ∧
    (∑ y, dosageError K ε d y = 1) ∧
    (∑ y, if y ≠ d then dosageError K ε d y else 0) = ε ∧
    (∃ p : PMF (Fin (K + 1)), ∀ y, (p y).toReal = dosageError K ε d y) ∧
    (∀ L : Fin (K + 1) → ℝ,
      E d L = ∑ d', L d' * dosageError K ε d d') ∧
    (∀ r₁ r₂ : ℕ,
      E d (readLikelihood K δ r₁ r₂) =
        ∑ d' : Fin (K + 1),
          ((r₁ + r₂).choose r₁ : ℝ) * readProbability K δ d' ^ r₁ *
            (1 - readProbability K δ d') ^ r₂ * dosageError K ε d d') ∧
    (∀ L : Fin (K + 1) → ℝ,
      E d L = (1 - ε) * L d + ε / K * ((∑ d', L d') - L d)) ∧
    (∀ L : Fin (K + 1) → ℝ, (∀ d', L d' ∈ Set.Icc 0 1) →
      E d L ∈ Set.Icc 0 1) ∧
    (∀ y : Fin (K + 1),
      (∑ d' : Fin (K + 1), if y = d' then (1 : ℝ) else 0) = 1 ∧
      E d (fun d' => if y = d' then 1 else 0) = dosageError K ε d y) ∧
    E d (fun _ => 1) = 1) ∧
  (∀ d' : Fin (K + 1), ∃ q : unitInterval,
    (q : ℝ) = readProbability K δ d' ∧
    ∀ r₁ r₂ : ℕ,
      (binomial (r₁ + r₂) q).real {r₁} = readLikelihood K δ r₁ r₂ d') ∧
  (∀ (Genotype Hidden : Type*) (alleles : Genotype → Hidden → Fin K → Bool)
      (G : Genotype) (s : Hidden) (L : Fin (K + 1) → ℝ),
    inheritedLikelihood K E alleles G s L =
      (1 - ε) * L (alleleDosage K (alleles G s)) +
        ε / K * ((∑ d', L d') - L (alleleDosage K (alleles G s)))) ∧
  (∀ (Genotype Hidden Obs : Type*) [Fintype Hidden] [Fintype Obs]
      [MeasurableSpace Hidden] [MeasurableSingletonClass Hidden]
      [MeasurableSpace Obs] [MeasurableSingletonClass Obs]
      (N T : ℕ) (alleles : Genotype → Fin N → Fin T → Hidden → Fin K → Bool)
      (G : Genotype) (p : Genotype → Fin N → PMF Hidden)
      (L : Fin N → Fin T → Fin (K + 1) → PMF Obs),
    ∃ R : (Fin N → Hidden) → PMF (Fin N → Fin T → Obs),
      (∀ (s : Fin N → Hidden) (y : Fin N → Fin T → Obs),
        (R s y).toReal =
          ∏ i, ∏ t, inheritedLikelihood K E (fun G s => alleles G i t s) G (s i)
            (fun d' => (L i t d' (y i t)).toReal)) ∧
      (∀ s, iIndepFun (fun j : Fin N × Fin T => fun y => y j.1 j.2)
        (R s).toMeasure) ∧
      ∃ P : PMF ((Fin N → Hidden) × (Fin N → Fin T → Obs)),
      (∀ (s : Fin N → Hidden) (y : Fin N → Fin T → Obs),
        (P (s, y)).toReal =
          (∏ i, (p G i (s i)).toReal) * (R s y).toReal) ∧
      iIndepFun (fun i : Fin N => fun x => x.2 i) P.toMeasure ∧
      (∀ y : Fin N → Fin T → Obs,
        (∑ s : Fin N → Hidden, (P (s, y)).toReal) =
          ∏ i : Fin N, ∑ s : Hidden,
            (p G i s).toReal *
              ∏ t, inheritedLikelihood K E (fun G s => alleles G i t s) G s
                (fun d' => (L i t d' (y i t)).toReal)))

/-- Dosage and read-count likelihoods for polyploid genotypes: an emission function with
uniform dosage errors, fixed-depth binomial reads, and marginalization of general observation
likelihoods. Its defining conditions include the likelihood-vector formula, called-dosage
recovery, missing-data likelihood one, and conditional independence of offspring given phased
parental genotypes. Positive ploidy excludes division by zero; both error probabilities lie
in `[0,1]`. Likelihood vectors need not sum to one over dosages. The read model conditions on
total depth and specifies no distribution for depth itself.

Hidden parental-origin states and phased genotypes determine true allele-2 dosage by
`alleleDosage`. In the joint-law condition, `N` counts offspring, `T` counts markers, and
`Hidden` records a complete path: its law retains correlations between markers. `R` is the
observation law conditional on these paths and fixed phased genotypes `G`; `P` integrates the
paths and makes offspring observation sequences independent for each fixed `G`.
For tetraploids, take `K = 4`, `T = n + 1`, `Hidden = Meiosis n × Meiosis n`, and
`alleles G i t = tetraploidAlleles n t (fun a => G a t)` for marker-indexed phased genotypes.
Use the prerequisite's `independentGametes p q` for complete parental-origin paths as the
hidden law, also with `p = q` under selfing. Finite hidden and observation spaces with
measurable singletons make the discrete conditional laws precise; fixed-depth reads fit
this formulation. Taking `T = 1` gives the fixed-marker offspring law.

Source: C. Zheng, R. R. Amadeu, P. R. Muñoz and J. B. Endelman,
"Haplotype reconstruction in connected tetraploid F1 populations", Genetics 219 (2021),
iyab106, PolyOrigin genotype model, equations (1)–(5),
https://doi.org/10.1093/genetics/iyab106, PMCID PMC8633103. -/
public def_wanted dosage_and_read_count_likelihoods (K : ℕ) (hK : 0 < K) (ε δ : ℝ)
    (hε : ε ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1) :
    { E : Fin (K + 1) → (Fin (K + 1) → ℝ) → ℝ // EmissionConditions K ε δ E }

end WantedExt.Biology.PolyploidEmissionWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import MathlibExt.InformationTheory.EntropyReduction
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Maximum-entropy base-pair queries on RNA structure ensembles

Li and Reidys locate the target structure of an RNA sequence within a structure ensemble by bit
queries: the query `X_{i,j}` asks whether the base pair `(i, j)` belongs to the structure. Fix a
sequence `s` over an alphabet `B`, a complementarity relation `pair` and a minimum hairpin size
`m`, and let `p` be a probability law on the finite set `structures pair m s` of secondary
structures of `s`: the structure ensemble `Ω`, for instance a Boltzmann distribution or the
frequencies of a sample of structures. The query `X_{i,j}` splits `Ω` into the structures without
and with `(i, j)`, and it answers `1` with the base-pair probability
`p_{i,j} = ∑_{P ∋ (i, j)} p(P)`. Entropies, conditional entropies and entropy reductions are those
of `MathlibExt.InformationTheory.EntropyReduction`, in bits.

## Main definitions

* `basePairQuery pair m s i j`: the bit query `X_{i,j}` on the secondary structures of `s`.
* `productWeightLaw pair m s w hw`: for nonnegative base-pair weights `w`, the law that gives a
  structure `P` the probability `weight w P / ∑_Q weight w Q` (`PartitionFunction.weight`).

## Main results

* `maxEntropy_basePairQueries`: under the product-weight law, `p_{i,j}` is McCaskill's base-pair
  probability `PartitionFunction.pairProb`, and for Boltzmann weights that law is the Boltzmann
  distribution of the additive energy model; and for every structure ensemble, the three
  propositions of Li and Reidys: a structure of probability at least `f(H(Ω))` when the
  structural entropy `H(Ω)` is at most one bit, the entropy reduction
  `R(Ω, X_{i,j}) = H(X_{i,j})` of every base-pair query, and the optimality of a maximum-entropy
  query.

## References

* T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
  Theory*, arXiv:1909.05744 (2019): Sections 2.2–2.4 and 4.1, Appendices F and G; published in
  Algorithms for Molecular Biology 15 (2020), article 15.
* J. S. McCaskill, *The equilibrium partition function and base pair binding probabilities for
  RNA secondary structure*, Biopolymers 29 (1990), 1105–1119.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.BasePairQueries

open Cslib.Bioinformatics.RNA.PartitionFunction Real _root_.InformationTheory

variable {B : Type*} (pair : B → B → Prop) (m : ℕ) (s : List B)

/-- **Base-pair query.** For a sequence $s$ with complementarity relation `pair` and minimum
hairpin size $m$, and for positions $i$ and $j$, the bit query $X_{i,j}$ on the secondary
structures of $s$ asks whether $(i, j)$ is a base pair of the structure: $X_{i,j}(P)$ is `true`
(the answer $1$) when $(i, j) \in P$, and `false` (the answer $0$) otherwise. Li and Reidys define
$X_{i,j}$ on a structure ensemble for a base pair $(i, j)$ of positions of the sequence.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 2.3. -/
def basePairQuery (i j : ℕ) (P : structures pair m s) : Bool :=
  decide ((i, j) ∈ (P : Finset (ℕ × ℕ)))

/-- **Product-weight law of secondary structures.** For a sequence $s$ with complementarity
relation `pair` and minimum hairpin size $m$, and for nonnegative base-pair weights $w$, the
probability law on the secondary structures of $s$ that gives the structure $P$ the probability
$$\frac{\prod_{(a, b) \in P} w(a, b)}{\sum_{Q} \prod_{(a, b) \in Q} w(a, b)},$$
the sum running over all secondary structures $Q$ of $s$.

Source: derived here from the structure weights `PartitionFunction.weight` of the additive
base-pair energy model of `Cslib.Bioinformatics.RNA.PartitionFunction`. -/
noncomputable def productWeightLaw (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    PMF (structures pair m s) :=
  PMF.ofFintype
    (fun P ↦ ENNReal.ofReal
      (weight w (P : Finset (ℕ × ℕ)) / ∑ Q ∈ structures pair m s, weight w Q)) (by
    have hZ := one_le_sum_weight pair m s w hw
    have hwt (Q : Finset (ℕ × ℕ)) : 0 ≤ weight w Q := Finset.prod_nonneg fun q _ ↦ hw q.1 q.2
    rw [← ENNReal.ofReal_sum_of_nonneg fun P _ ↦ div_nonneg (hwt _) (by linarith),
      ← Finset.sum_div, Finset.sum_coe_sort (structures pair m s) (fun Q ↦ weight w Q),
      div_self (by linarith), ENNReal.ofReal_one])

-- The query of `(i, j)` answers `1` with the total probability of the structures containing
-- `(i, j)`.
theorem toReal_map_basePairQuery (p : PMF (structures pair m s)) (i j : ℕ) :
    ((p.map (basePairQuery pair m s i j)) true).toReal =
      ∑ P : structures pair m s with (i, j) ∈ P.1, (p P).toReal := by
  classical
  rw [PMF.toReal_map_apply_of_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases h : (i, j) ∈ (P : Finset (ℕ × ℕ)) <;> simp [basePairQuery, h]

-- The probability of a structure under the product-weight law.
theorem productWeightLaw_apply (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (P : structures pair m s) :
    (productWeightLaw pair m s w hw P).toReal =
      weight w (P : Finset (ℕ × ℕ)) / ∑ Q ∈ structures pair m s, weight w Q := by
  have hZ := one_le_sum_weight pair m s w hw
  have hwt : 0 ≤ weight w (P : Finset (ℕ × ℕ)) := Finset.prod_nonneg fun q _ ↦ hw q.1 q.2
  rw [productWeightLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg hwt (by linarith))]

-- Under the product-weight law, the query of `(i, j)` answers `1` with McCaskill's base-pair
-- probability `pairProb`.
theorem basePairQuery_productWeightLaw (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j) (i j : ℕ) :
    (((productWeightLaw pair m s w hw).map (basePairQuery pair m s i j)) true).toReal =
      pairProb pair m s w i j := by
  classical
  set Z := ∑ Q ∈ structures pair m s, weight w Q
  have hterm (P : structures pair m s) :
      (productWeightLaw pair m s w hw P).toReal *
          (if basePairQuery pair m s i j P = true then 1 else 0) =
        if (i, j) ∈ (P : Finset (ℕ × ℕ)) then weight w (P : Finset (ℕ × ℕ)) / Z else 0 := by
    rw [productWeightLaw_apply]
    by_cases h : (i, j) ∈ (P : Finset (ℕ × ℕ)) <;> simp [basePairQuery, h, Z]
  rw [PMF.toReal_map_apply_of_fintype]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (structures pair m s)
      (fun Q ↦ if (i, j) ∈ Q then weight w Q / Z else 0), ← Finset.sum_filter,
    ← Finset.sum_div, pairProb]

-- With Boltzmann weights `exp (-e i j / RT)`, the product-weight law is the Boltzmann
-- distribution `exp (-E(P) / RT) / Z` of the additive energy `E = energy e`.
theorem productWeightLaw_boltzmann (e : ℕ → ℕ → ℝ) (RT : ℝ) (P : structures pair m s) :
    (productWeightLaw pair m s (fun i j ↦ exp (-e i j / RT)) (fun _ _ ↦ (exp_pos _).le)
        P).toReal =
      exp (-energy e (P : Finset (ℕ × ℕ)) / RT) / partitionFunction pair m s e RT := by
  have hw (Q : Finset (ℕ × ℕ)) :
      weight (fun i j ↦ exp (-e i j / RT)) Q = exp (-energy e Q / RT) := by
    rw [weight, ← exp_sum, energy, ← Finset.sum_neg_distrib, Finset.sum_div]
  rw [productWeightLaw_apply, partitionFunction, hw]
  simp_rw [hw]

/-- **Bit queries on an RNA structure ensemble.** Let $s$ be a sequence over an alphabet $B$ with
complementarity relation `pair` and minimum hairpin size $m$, and let $p$ be any probability law
on the secondary structures of $s$: the structure ensemble $\Omega$, such as a Boltzmann
distribution or the frequencies of a sample of structures. Write $H$ for Shannon entropy in bits;
$X_{i,j}$ for the base-pair query of the positions $i$ and $j$ (`basePairQuery`) and
$p_{i,j} = \mathbb P(X_{i,j} = 1)$ for the probability that it answers $1$; $\Omega_0^{i,j}$ and
$\Omega_1^{i,j}$ for the blocks of the structures without and with $(i, j)$, and
$H(\Omega_k^{i,j})$ for the entropy of the law renormalized to a block (`blockEntropy`, $0$ for a
block of probability $0$); $H(\Omega \mid X_{i,j})$ for the conditional entropy
(`featureConditionalEntropy`); and $R(\Omega, X_{i,j}) = H(\Omega) - H(\Omega \mid X_{i,j})$ for
the entropy reduction (`entropyReduction`). Then:

0. (base-pair probabilities) $p_{i,j} = \sum_{P \ni (i, j)} p(P)$, the total probability of the
   structures that contain $(i, j)$; for nonnegative base-pair weights $w$ and the product-weight
   law (`productWeightLaw`), $p_{i,j}$ is McCaskill's base-pair probability $P(i, j)$
   (`pairProb`) for all $i, j$; and for Boltzmann weights $w(i, j) = e^{-e(i, j)/RT}$ that law
   gives each structure $P$ its Boltzmann probability $e^{-E(P)/RT} / Z$, where
   $E(P) = \sum_{(a, b) \in P} e(a, b)$ (`energy`) and $Z$ is the partition function
   (`partitionFunction`);
1. (distinguished structure) for $0 \le E \le 1$, $f(E)$ (`distinguishedBound E`) is the only
   $q \in [1/2, 1]$ with $-q \log_2 q - (1 - q) \log_2 (1 - q) = E$; moreover $f(1) = 0.5$,
   $0.8999 < f(0.469) < 0.9$ and $0.95 < f(0.286) < 0.9501$; and if $H(\Omega) \le 1$, some
   structure has probability at least $f(H(\Omega))$;
2. (entropy reduction) for all $i, j$,
   $H(\Omega \mid X_{i,j}) = (1 - p_{i,j}) H(\Omega_0^{i,j}) + p_{i,j} H(\Omega_1^{i,j})$ and
   $R(\Omega, X_{i,j}) = H(X_{i,j}) = -p_{i,j} \log_2 p_{i,j} - (1 - p_{i,j}) \log_2 (1 - p_{i,j})$,
   with $0 \log_2 0$ read as $0$;
3. (maximum-entropy query) if the pair $(i_0, j_0)$ maximizes $H(X_{i,j})$ over all pairs of
   positions, then for all $i, j$, with
   $D_{i,j} = \lvert \mathbb P(\Omega_0^{i,j}) - \mathbb P(\Omega_1^{i,j}) \rvert$, we have
   $D_{i_0,j_0} \le D_{i,j}$ and $R(\Omega, X_{i_0,j_0}) \ge R(\Omega, X_{i,j})$.

Li and Reidys state Propositions 2 and 3 for a structure ensemble of a sequence (a Boltzmann
ensemble or a sample of it) and its base pairs, and Proposition 1 for a sample of structures with
structural entropy $0 \le E \le 1$, giving $f(1) = 0.5$, $f(0.469) \approx 0.9$ and
$f(0.286) \approx 0.95$.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Sections 2.2 and 2.3 (structure ensemble, base-pair
probabilities, bit queries) and Section 4.1 (Propositions 1–3), proved in Appendices F and G;
J. S. McCaskill, Biopolymers 29 (1990), 1105–1119 (base-pair probabilities). -/
theorem maxEntropy_basePairQueries :
    (∀ (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j) (i j : ℕ),
        (((productWeightLaw pair m s w hw).map (basePairQuery pair m s i j)) true).toReal =
          pairProb pair m s w i j) ∧
      (∀ (e : ℕ → ℕ → ℝ) (RT : ℝ) (P : structures pair m s),
        (productWeightLaw pair m s (fun i j ↦ exp (-e i j / RT)) (fun _ _ ↦ (exp_pos _).le)
            P).toReal =
          exp (-energy e (P : Finset (ℕ × ℕ)) / RT) / partitionFunction pair m s e RT) ∧
      (∀ E : ℝ, 0 ≤ E → E ≤ 1 →
        distinguishedBound E ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
          -distinguishedBound E * logb 2 (distinguishedBound E) -
              (1 - distinguishedBound E) * logb 2 (1 - distinguishedBound E) = E ∧
          ∀ q ∈ Set.Icc (1 / 2 : ℝ) 1, -q * logb 2 q - (1 - q) * logb 2 (1 - q) = E →
            q = distinguishedBound E) ∧
      distinguishedBound 1 = 0.5 ∧
      (0.8999 < distinguishedBound 0.469 ∧ distinguishedBound 0.469 < 0.9) ∧
      (0.95 < distinguishedBound 0.286 ∧ distinguishedBound 0.286 < 0.9501) ∧
      ∀ p : PMF (structures pair m s),
        (∀ i j : ℕ, ((p.map (basePairQuery pair m s i j)) true).toReal =
          ∑ P : structures pair m s with (i, j) ∈ P.1, (p P).toReal) ∧
        (shannonEntropy p ≤ 1 → ∃ P, distinguishedBound (shannonEntropy p) ≤ (p P).toReal) ∧
        (∀ i j : ℕ,
          featureConditionalEntropy p (basePairQuery pair m s i j) =
              (1 - ((p.map (basePairQuery pair m s i j)) true).toReal) *
                  blockEntropy p (basePairQuery pair m s i j) false +
                ((p.map (basePairQuery pair m s i j)) true).toReal *
                  blockEntropy p (basePairQuery pair m s i j) true ∧
            entropyReduction p (basePairQuery pair m s i j) =
              shannonEntropy (p.map (basePairQuery pair m s i j)) ∧
            shannonEntropy (p.map (basePairQuery pair m s i j)) =
              -((p.map (basePairQuery pair m s i j)) true).toReal *
                  logb 2 ((p.map (basePairQuery pair m s i j)) true).toReal -
                (1 - ((p.map (basePairQuery pair m s i j)) true).toReal) *
                  logb 2 (1 - ((p.map (basePairQuery pair m s i j)) true).toReal)) ∧
        ∀ i₀ j₀ : ℕ,
          (∀ i j : ℕ, shannonEntropy (p.map (basePairQuery pair m s i j)) ≤
            shannonEntropy (p.map (basePairQuery pair m s i₀ j₀))) →
          ∀ i j : ℕ,
            |((p.map (basePairQuery pair m s i₀ j₀)) false).toReal -
                ((p.map (basePairQuery pair m s i₀ j₀)) true).toReal| ≤
              |((p.map (basePairQuery pair m s i j)) false).toReal -
                ((p.map (basePairQuery pair m s i j)) true).toReal| ∧
            entropyReduction p (basePairQuery pair m s i j) ≤
              entropyReduction p (basePairQuery pair m s i₀ j₀) := by
  obtain ⟨hone, h469, h286⟩ := distinguishedBound_examples
  refine ⟨basePairQuery_productWeightLaw pair m s, productWeightLaw_boltzmann pair m s,
    fun E hE₀ hE₁ ↦ ?_, hone, h469, h286, fun p ↦ ⟨toReal_map_basePairQuery pair m s p,
      exists_distinguishedBound_le p, fun i j ↦ entropyReduction_bool p _,
      fun i₀ j₀ hmax i j ↦ ?_⟩⟩
  · obtain ⟨hmem, hval, huniq⟩ := distinguishedBound_spec hE₀ hE₁
    rw [one_div]
    refine ⟨hmem, by rwa [← binEntropy_div_log_two], fun q hq hqE ↦ huniq q hq ?_⟩
    rwa [binEntropy_div_log_two]
  · exact maxEntropyQuery_optimal p (fun ij : ℕ × ℕ ↦ basePairQuery pair m s ij.1 ij.2)
      (i₀ := (i₀, j₀)) (fun ij ↦ hmax ij.1 ij.2) (i, j)

end Cslib.Bioinformatics.RNA.BasePairQueries

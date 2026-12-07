/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.SparseSankoff
public import MathlibExt.InformationTheory.EntropyReduction
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Maximum-entropy base-pair queries on RNA structure ensembles

Li and Reidys locate the target structure of an RNA sequence within a structure ensemble by bit
queries: the query `X_{i,j}` asks whether the base pair `(i, j)` belongs to the structure. Fix a
sequence `s` over an alphabet `B`, a complementarity relation `pair` and a minimum hairpin size
`m`, and let `p` be a probability law on the finite set `structures pair m s` of secondary
structures of `s`: the structure ensemble `Ω`. The query `X_{i,j}` splits `Ω` into the structures
without and with `(i, j)`, and it answers `1` with the base-pair probability
`p_{i,j} = ∑_{P ∋ (i, j)} p(P)`. A structure ensemble `E` of
`Cslib.Bioinformatics.RNA.SparseSankoff` (nonnegative weights on finitely many secondary
structures, such as the multiplicities of a sample of structures) whose total weight is positive
gives such a law, `ensembleLaw E`, under which
`p_{i,j}` is the ensemble's base-pair probability `E.pairProb (i, j)`. McCaskill's product-weight
ensemble `SparseSankoff.ofWeight` and the Boltzmann ensemble `SparseSankoff.boltzmann` of a loop
energy model are such ensembles. Entropies, conditional entropies and entropy reductions are those
of `MathlibExt.InformationTheory.EntropyReduction`, in bits.

## Main definitions

* `basePairQuery pair m s i j`: the bit query `X_{i,j}` on the secondary structures of `s`.
* `ensembleLaw pair m s E hE`: the law on the secondary structures of `s` of a structure ensemble
  `E` of positive total weight, which gives each structure its ensemble probability.

## Main results

* `maxEntropy_basePairQueries`: under the law of a structure ensemble of positive total weight,
  `p_{i,j}` is the ensemble's base-pair probability, which for McCaskill's product-weight ensemble
  is `PartitionFunction.pairProb`; the law of the Boltzmann ensemble of a loop energy model at
  thermal energy `RT` gives each structure its Boltzmann probability, for every real `RT`, with
  `x / 0` read as `0` at `RT = 0` (the source's version: `RT > 0`, with `R` the gas constant and `T`
  the absolute temperature); and, for every probability law on the structures, the three
  propositions of Li and Reidys: a structure of probability at least `f(H(Ω))` when the structural
  entropy `H(Ω)` is at most one bit, the entropy reduction `R(Ω, X_{i,j}) = H(X_{i,j})` of every
  base-pair query, and the optimality of a maximum-entropy query.

## References

* T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
  Theory*, arXiv:1909.05744 (2019): Sections 2.2–2.4 and 4.1, Appendices F and G; published in
  Algorithms for Molecular Biology 15 (2020), article 15.
* J. S. McCaskill, *The equilibrium partition function and base pair binding probabilities for
  RNA secondary structure*, Biopolymers 29 (1990), 1105–1119.
* S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, *SPARSE: quadratic time simultaneous
  alignment and folding of RNAs without sequence-based heuristics*, Bioinformatics 31(15) (2015),
  Section 3.3 (structure ensembles).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.BasePairQueries

open Cslib.Bioinformatics.RNA.PartitionFunction Real _root_.InformationTheory

variable {B : Type*} (pair : B → B → Prop) (m : ℕ) (s : List B)

/-- **Base-pair query.** For a sequence $s$ with complementarity relation `pair` and minimum
hairpin size $m$, and for positions $i$ and $j$, the bit query $X_{i,j}$ on the secondary
structures of $s$ asks whether $(i, j)$ is a base pair of the structure: $X_{i,j}(P)$ is `true`
(the answer $1$) when $(i, j) \in P$, and `false` (the answer $0$) otherwise. The source's
version: Li and Reidys define $X_{i,j}$ on the structure ensemble for a base pair $(i, j)$ of
positions of the sequence.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 2.3. -/
def basePairQuery (i j : ℕ) (P : structures pair m s) : Bool :=
  decide ((i, j) ∈ (P : Finset (ℕ × ℕ)))

-- The query of `(i, j)` answers `1` with the total probability of the structures containing
-- `(i, j)`.
theorem toReal_map_basePairQuery (p : PMF (structures pair m s)) (i j : ℕ) :
    ((p.map (basePairQuery pair m s i j)) true).toReal =
      ∑ P : structures pair m s with (i, j) ∈ P.1, (p P).toReal := by
  classical
  rw [PMF.toReal_map_apply_of_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases h : (i, j) ∈ (P : Finset (ℕ × ℕ)) <;> simp [basePairQuery, h]

/-! ### The law of a structure ensemble -/

section Ensemble

variable (E : SparseSankoff.Ensemble pair m s ℝ)

-- The ensemble probabilities of the single structures add up, over the structures in an event,
-- to the ensemble probability of the event.
theorem sum_prob_eq_prob (e : Finset (ℕ × ℕ) → Prop) [DecidablePred e] :
    ∑ P : structures pair m s with e P.1, E.prob (fun Q ↦ Q = P.1) = E.prob e := by
  classical
  have hsub : E.support ⊆ structures pair m s := fun Q hQ ↦
    (mem_structures pair m s Q).mpr (E.isStructure Q hQ)
  have hone (Q : Finset (ℕ × ℕ)) :
      ∑ R ∈ E.support with R = Q, E.weight R = if Q ∈ E.support then E.weight Q else 0 := by
    rw [Finset.filter_eq']
    split_ifs <;> simp
  simp only [SparseSankoff.Ensemble.prob, hone]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_filter, Finset.sum_coe_sort (structures pair m s)
      (fun Q ↦ if e Q then (if Q ∈ E.support then E.weight Q else 0) else 0), Finset.sum_filter,
    ← Finset.sum_subset hsub (fun Q _ hQ ↦ by simp [hQ])]
  exact Finset.sum_congr rfl fun Q hQ ↦ by simp [hQ]

-- An ensemble of positive total weight gives the certain event the probability `1`.
theorem prob_true_of_pos (hE : 0 < ∑ Q ∈ E.support, E.weight Q) : E.prob (fun _ ↦ True) = 1 := by
  rw [SparseSankoff.Ensemble.prob, Finset.filter_true, div_self hE.ne']

/-- **Law of a structure ensemble.** For a structure ensemble $\mathcal E$ of the sequence $s$
(`SparseSankoff.Ensemble`: nonnegative weights $w$ on a finite set $S$ of secondary structures of
$s$) whose total weight $Z = \sum_{Q \in S} w(Q)$ is positive, the probability law on the secondary
structures of $s$ that gives the structure $P$ the probability $w(P) / Z$ if $P \in S$ and $0$
otherwise, the ensemble probability that a structure of $\mathcal E$ is $P$ (`Ensemble.prob`). The
source's version: Li and Reidys take the Boltzmann distribution $p(s) = e^{-E(s)/RT} / Z$ on all
secondary structures, with $E(s)$ the free energy of $s$, or a sample of $N$ structures with
$p(s) = f(s) / N$ for the multiplicity $f(s)$ of $s$.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 2.2 (the structure ensemble as a discrete probability
space on the secondary structures, and its samples). -/
noncomputable def ensembleLaw (hE : 0 < ∑ Q ∈ E.support, E.weight Q) :
    PMF (structures pair m s) :=
  PMF.ofFintype (fun P ↦ ENNReal.ofReal (E.prob fun Q ↦ Q = (P : Finset (ℕ × ℕ)))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun P _ ↦ E.prob_nonneg _]
    have h := sum_prob_eq_prob pair m s E fun _ ↦ True
    simp only [Finset.filter_true] at h
    rw [h, prob_true_of_pos pair m s E hE, ENNReal.ofReal_one])

-- The law of an ensemble gives each structure its ensemble probability.
theorem ensembleLaw_apply (hE : 0 < ∑ Q ∈ E.support, E.weight Q) (P : structures pair m s) :
    (ensembleLaw pair m s E hE P).toReal = E.prob fun Q ↦ Q = (P : Finset (ℕ × ℕ)) := by
  rw [ensembleLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (E.prob_nonneg _)]

-- The law of an ensemble gives a structure its weight over the total weight, or `0` off the
-- support.
theorem ensembleLaw_apply_eq_ite (hE : 0 < ∑ Q ∈ E.support, E.weight Q)
    (P : structures pair m s) :
    (ensembleLaw pair m s E hE P).toReal =
      if (P : Finset (ℕ × ℕ)) ∈ E.support then
        E.weight P / ∑ Q ∈ E.support, E.weight Q else 0 := by
  classical
  rw [ensembleLaw_apply, SparseSankoff.Ensemble.prob, Finset.filter_eq']
  split_ifs <;> simp

-- The law of an ensemble gives each event its ensemble probability.
theorem sum_ensembleLaw (hE : 0 < ∑ Q ∈ E.support, E.weight Q) (e : Finset (ℕ × ℕ) → Prop)
    [DecidablePred e] :
    ∑ P : structures pair m s with e P.1, (ensembleLaw pair m s E hE P).toReal = E.prob e := by
  simp only [ensembleLaw_apply]
  exact sum_prob_eq_prob pair m s E e

-- Under the law of an ensemble, the query of `(i, j)` answers `1` with the ensemble's base-pair
-- probability.
theorem basePairQuery_ensembleLaw (hE : 0 < ∑ Q ∈ E.support, E.weight Q) (i j : ℕ) :
    (((ensembleLaw pair m s E hE).map (basePairQuery pair m s i j)) true).toReal =
      E.pairProb (i, j) := by
  rw [toReal_map_basePairQuery]
  exact sum_ensembleLaw pair m s E hE fun Q ↦ (i, j) ∈ Q

end Ensemble

/-! ### McCaskill's product-weight ensemble and the Boltzmann ensemble -/

-- McCaskill's product-weight ensemble has total weight at least `1`, so positive.
theorem sum_weight_ofWeight_pos (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    0 < ∑ Q ∈ (SparseSankoff.ofWeight pair m s w hw).support,
      (SparseSankoff.ofWeight pair m s w hw).weight Q :=
  zero_lt_one.trans_le (one_le_sum_weight pair m s w hw)

-- The law of McCaskill's product-weight ensemble gives a structure its weight over the total
-- weight.
theorem ensembleLaw_ofWeight_apply (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (P : structures pair m s) :
    (ensembleLaw pair m s (SparseSankoff.ofWeight pair m s w hw)
        (sum_weight_ofWeight_pos pair m s w hw) P).toReal =
      weight w (P : Finset (ℕ × ℕ)) / ∑ Q ∈ structures pair m s, weight w Q := by
  rw [ensembleLaw_apply_eq_ite]
  exact ite_eq_left P.2

-- Under McCaskill's product-weight ensemble, the query of `(i, j)` answers `1` with McCaskill's
-- base-pair probability `pairProb`.
theorem basePairQuery_ofWeight (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j) (i j : ℕ) :
    (((ensembleLaw pair m s (SparseSankoff.ofWeight pair m s w hw)
        (sum_weight_ofWeight_pos pair m s w hw)).map (basePairQuery pair m s i j)) true).toReal =
      pairProb pair m s w i j := by
  rw [basePairQuery_ensembleLaw, SparseSankoff.pairProb_ofWeight]

-- The Boltzmann ensemble of a loop energy model has positive total weight, for every real `RT`.
theorem sum_weight_boltzmann_pos (L : Zuker.LoopEnergy) (RT : ℝ) :
    0 < ∑ Q ∈ (SparseSankoff.boltzmann pair m s L RT).support,
      (SparseSankoff.boltzmann pair m s L RT).weight Q := by
  have he : (∅ : Finset (ℕ × ℕ)) ∈ structures pair m s :=
    (mem_structures pair m s ∅).mpr ⟨by simp, by simp, by simp, by simp⟩
  change 0 < ∑ Q ∈ structures pair m s, exp (-Zuker.freeEnergy L Q / RT)
  exact Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨_, he⟩

-- The law of the Boltzmann ensemble gives each structure its Boltzmann probability, for every real
-- `RT`, with `x / 0` read as `0` at `RT = 0`.
theorem ensembleLaw_boltzmann_apply (L : Zuker.LoopEnergy) (RT : ℝ) (P : structures pair m s) :
    (ensembleLaw pair m s (SparseSankoff.boltzmann pair m s L RT)
        (sum_weight_boltzmann_pos pair m s L RT) P).toReal =
      exp (-Zuker.freeEnergy L P / RT) /
        ∑ Q ∈ structures pair m s, exp (-Zuker.freeEnergy L Q / RT) := by
  rw [ensembleLaw_apply_eq_ite]
  exact ite_eq_left P.2

/-- **Bit queries on an RNA structure ensemble.** Let $s$ be a sequence over an alphabet $B$ with
complementarity relation `pair` and minimum hairpin size $m$, and let $p$ be any probability law
on the secondary structures of $s$: the structure ensemble $\Omega$. Write $H$ for Shannon entropy
in bits; $X_{i,j}$ for the base-pair query of the positions $i$ and $j$ (`basePairQuery`) and
$p_{i,j} = \mathbb P(X_{i,j} = 1)$ for the probability that it answers $1$; $\Omega_0^{i,j}$ and
$\Omega_1^{i,j}$ for the blocks of the structures without and with $(i, j)$, and
$H(\Omega_k^{i,j})$ for the entropy of the law renormalized to a block (`blockEntropy`, $0$ for a
block of probability $0$); $H(\Omega \mid X_{i,j})$ for the conditional entropy
(`featureConditionalEntropy`); and $R(\Omega, X_{i,j}) = H(\Omega) - H(\Omega \mid X_{i,j})$ for
the entropy reduction (`entropyReduction`). Then:

- *Base-pair probabilities.* $p_{i,j} = \sum_{P \ni (i, j)} p(P)$, the total probability of the
  structures that contain $(i, j)$. If $p$ is the law (`ensembleLaw`) of a structure ensemble
  $\mathcal E$ of positive total weight (`SparseSankoff.Ensemble`: nonnegative weights on finitely
  many secondary structures, such as the multiplicities of a sample), then $p_{i,j}$ is the
  ensemble's base-pair probability $\Pr[(i, j) \mid \mathcal E]$ (`Ensemble.pairProb`). For
  McCaskill's ensemble of nonnegative base-pair weights $w$ (`SparseSankoff.ofWeight`), $p_{i,j}$
  is McCaskill's base-pair probability $P(i, j)$ (`PartitionFunction.pairProb`). The law of the
  Boltzmann ensemble of a loop energy model $L$ at thermal energy $RT$ (`SparseSankoff.boltzmann`)
  gives each structure $P$ the probability $e^{-F(P)/RT} / \sum_Q e^{-F(Q)/RT}$, the sum running
  over all secondary structures $Q$ of $s$, where $F$ is the free energy of $L$
  (`Zuker.freeEnergy`); this holds for every real $RT$, with $x / 0$ read as $0$ at $RT = 0$,
  where the law is uniform.
- *Distinguished structure.* For $0 \le E \le 1$, $f(E)$ (`distinguishedBound E`) is the only
  $q \in [1/2, 1]$ with $-q \log_2 q - (1 - q) \log_2 (1 - q) = E$; moreover $f(1) = 0.5$,
  $0.8999 < f(0.469) < 0.9$ and $0.95 < f(0.286) < 0.9501$; and if $H(\Omega) \le 1$, some
  structure has probability at least $f(H(\Omega))$.
- *Entropy reduction.* For all $i, j$,
  $H(\Omega \mid X_{i,j}) = (1 - p_{i,j}) H(\Omega_0^{i,j}) + p_{i,j} H(\Omega_1^{i,j})$ and
  $R(\Omega, X_{i,j}) = H(X_{i,j}) = -p_{i,j} \log_2 p_{i,j} - (1 - p_{i,j}) \log_2 (1 - p_{i,j})$,
  with $0 \log_2 0$ read as $0$.
- *Maximum-entropy query.* If the pair $(i_0, j_0)$ maximizes $H(X_{i,j})$ over all pairs of
  positions, then for all $i, j$, with
  $D_{i,j} = \lvert \mathbb P(\Omega_0^{i,j}) - \mathbb P(\Omega_1^{i,j}) \rvert$, we have
  $D_{i_0,j_0} \le D_{i,j}$ and $R(\Omega, X_{i_0,j_0}) \ge R(\Omega, X_{i,j})$.

The source's version: Li and Reidys take the Boltzmann distribution $p(s) = e^{-E(s)/RT} / Z$,
with $E(s)$ the free energy of $s$ in the Turner energy model, $R$ the gas constant and $T$ the
absolute temperature, so $RT > 0$ (Section 2.2), or a sample of it; they state Propositions 2 and
3 for this ensemble and its base pairs, and Proposition 1 for a sample with structural entropy
$0 \le E \le 1$, giving $f(1) = 0.5$, $f(0.469) \approx 0.9$ and $f(0.286) \approx 0.95$.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Sections 2.2 and 2.3 (structure ensemble, base-pair
probabilities, bit queries) and Section 4.1 (Propositions 1–3), proved in Appendices F and G; the
bounds on $f(0.469)$ and $f(0.286)$ are derived here; J. S. McCaskill, Biopolymers 29 (1990),
1105–1119 (base-pair probabilities). -/
theorem maxEntropy_basePairQueries :
    (∀ (ens : SparseSankoff.Ensemble pair m s ℝ) (hens : 0 < ∑ Q ∈ ens.support, ens.weight Q)
        (i j : ℕ),
        (((ensembleLaw pair m s ens hens).map (basePairQuery pair m s i j)) true).toReal =
          ens.pairProb (i, j)) ∧
      (∀ (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j) (i j : ℕ),
        (((ensembleLaw pair m s (SparseSankoff.ofWeight pair m s w hw)
            (sum_weight_ofWeight_pos pair m s w hw)).map
              (basePairQuery pair m s i j)) true).toReal =
          pairProb pair m s w i j) ∧
      (∀ (L : Zuker.LoopEnergy) (RT : ℝ) (P : structures pair m s),
        (ensembleLaw pair m s (SparseSankoff.boltzmann pair m s L RT)
            (sum_weight_boltzmann_pos pair m s L RT) P).toReal =
          exp (-Zuker.freeEnergy L P / RT) /
            ∑ Q ∈ structures pair m s, exp (-Zuker.freeEnergy L Q / RT)) ∧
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
  refine ⟨basePairQuery_ensembleLaw pair m s, basePairQuery_ofWeight pair m s,
    ensembleLaw_boltzmann_apply pair m s, fun E hE₀ hE₁ ↦ ?_, hone, h469, h286,
    fun p ↦ ⟨toReal_map_basePairQuery pair m s p, exists_distinguishedBound_le p,
      fun i j ↦ entropyReduction_bool p _, fun i₀ j₀ hmax i j ↦ ?_⟩⟩
  · obtain ⟨hmem, hval, huniq⟩ := distinguishedBound_spec hE₀ hE₁
    rw [one_div]
    refine ⟨hmem, by rwa [← binEntropy_div_log_two], fun q hq hqE ↦ huniq q hq ?_⟩
    rwa [binEntropy_div_log_two]
  · exact maxEntropyQuery_optimal p (fun ij : ℕ × ℕ ↦ basePairQuery pair m s ij.1 ij.2)
      (i₀ := (i₀, j₀)) (fun ij ↦ hmax ij.1 ij.2) (i, j)

end Cslib.Bioinformatics.RNA.BasePairQueries

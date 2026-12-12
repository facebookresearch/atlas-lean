/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.BinaryPrefix
public import CSLibExt.MachineLearning.Sequence.CliqueWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The identical-parent reduction for maximum-posterior genotyping

We sum over both parental orders, not over a single Viterbi path. A nonzero read pair
forces distinct prefix bits; thereafter the nonzero-branch chromosome supplies every allele.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.HaplotypeGenotyping

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence.HiddenMarkovLaw

/-- **Haplotype suffix.** For `t ≥ 0`, a suffix has `t+1` biallelic loci.

Sources: Duitama et al., Theorem 1, https://doi.org/10.1186/1471-2105-12-S1-S53. -/
abbrev Word (t : ℕ) := Fin (t + 1) → Bool

/-- **Multilocus dosage vector.** A first-locus dosage and `t+1` further dosages, each in
`{0,1,2}`, represent a genotype at `t+2` loci.

Sources: Duitama et al., equation (6), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
abbrev Call (t : ℕ) := Fin 3 × (Fin (t + 1) → Fin 3)

/-- **Genotype encoding of a binary word.** For any `t` and any word of `t+1` bits, the
first locus is heterozygous, and each subsequent dosage is the corresponding bit, as 0 or 1.

Sources: Duitama et al., Theorem 1, equation (7), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
def encodeWord {t : ℕ} (w : Fin (t + 1) → Bool) : Fin 3 × (Fin (t + 1) → Fin 3) :=
  (1, fun i => if w i then 1 else 0)

private theorem encode_injective {t : ℕ} : Function.Injective (@encodeWord t) := by
  intro u v h
  funext i
  have he : (if u i then (1 : Fin 3) else 0) = (if v i then 1 else 0) :=
    congrArg (fun g : Call t => g.2 i) h
  clear h
  cases hu : u i <;> cases hv : v i <;> simp_all

/-- **Diploid dosage.** For any pair of biallelic chromosome values, count the ones.

Sources: Duitama et al., equation (5), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
def dosage (a b : Bool) : Fin 3 :=
  if a then (if b then 2 else 1) else (if b then 1 else 0)

/-- **Dosage from two marked haplotypes.** For a suffix of `t+1` sites, `none` denotes the
all-zero chromosome and `some w` denotes a leading one followed by `w`. Take the sitewise
sums of the two bits, including the first (marker) site.

Sources: Duitama et al., Theorem 1, equation (7), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
def diploid {t : ℕ} : Option (Word t) → Option (Word t) → Call t
  | none, none => (0, fun _ => 0)
  | some w, none | none, some w => encodeWord w
  | some v, some w => (2, fun i => dosage (v i) (w i))

/-- **Opposite ordered marker reads.** Given a dosage `d` in `{0,1,2}`, the likelihood of
an error-free zero then an error-free one, under independent uniform chromosome sampling,
is `(1-d/2)(d/2)`.

Sources: Duitama et al., equations (1)–(3), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def readPair (d : Fin 3) : ℝ :=
  (1 - (d.val : ℝ) / 2) * ((d.val : ℝ) / 2)

/-- **Likelihood of one parental chromosome.** In the fair-prefix extension of any real binary
HMM on finitely many states, evaluate the length-`t+2` observation likelihood of the zero
chromosome (`none`) or of a one marker followed by a `t+1`-bit word (`some w`).

Sources: Duitama et al., Theorem 1, https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def chromosome {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ)
    (a : Option (Word t)) : ℝ :=
  likelihood (fairPrefix h) (marked a.isSome (a.elim (fun _ => false) (extend t))) (t + 1)

private theorem chromosome_none {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ) :
    chromosome h t none = 1 / 2 := by
  simp [chromosome, likelihood_fairPrefix]

private theorem chromosome_some {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ) (w : Word t) :
    chromosome h t (some w) = likelihood h (extend t w) t / 2 := by
  simpa [chromosome] using likelihood_fairPrefix h true (extend t w) t

/-- **Read-weighted genotype sum.** For a finite real binary HMM, a suffix length `t+1`,
and a real test function on dosages, sum over both independently drawn, ordered parental
chromosomes the product of their likelihoods, the opposite-marker read likelihood, and the
test function evaluated at their sitewise dosage sum.

Sources: Duitama et al., equations (5)–(7), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def readMass {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ)
    (f : Call t → ℝ) : ℝ :=
  ∑ a : Option (Word t), ∑ b : Option (Word t),
    chromosome h t a * chromosome h t b * readPair (diploid a b).1 * f (diploid a b)

private theorem readMass_eq {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ)
    (f : Call t → ℝ) :
    readMass h t f = (∑ w, likelihood h (extend t w) t * f (encodeWord w)) / 8 := by
  classical
  simp [readMass, Fintype.sum_option, chromosome_none, chromosome_some, diploid, readPair,
    encodeWord]
  ring_nf
  simp [mul_comm]
  rw [← Finset.mul_sum]
  ring

/-- **Multilocus genotype posterior for the two-marker-read instance.** Start the two
parental chromosomes independently from the identical fair-prefix extension of a finite real
binary HMM `h`, at `t+2` loci. Condition on an error-free zero and an error-free one at the
first locus and no other reads. For a dosage vector `g`, sum the products of the parental
likelihoods and the ordered-read likelihood over pairs giving `g`, and divide by the same sum
over all pairs. Division is totalized at zero; this is a probability for normalized `h`.

Sources: Duitama et al., equations (1)–(3), (6)–(7), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def genotypePosterior {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ)
    (g : Fin 3 × (Fin (t + 1) → Fin 3)) : ℝ :=
  readMass h t (fun z => if z = g then 1 else 0) / readMass h t (fun _ => 1)

/-- **Genotype posterior equals emitted-string probability.** For any normalized finite-state
binary HMM and any suffix of length `t+1`, the posterior of its heterozygous-marker encoding
in the identical-parent construction is its source likelihood. Every dosage vector outside
that encoding has posterior zero. Thus the normalizing factor in (7) is one for these reads.

Sources: Duitama et al., Theorem 1, equation (7), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
theorem posterior_fairPrefix {S : Type*} [Fintype S] {h : HMM S Bool ℝ} (hn : Normalized h)
    (t : ℕ) :
    (∀ w : Fin (t + 1) → Bool,
      genotypePosterior h t (encodeWord w) = likelihood h (extend t w) t) ∧
    (∀ g : Fin 3 × (Fin (t + 1) → Fin 3), (¬ ∃ w, encodeWord w = g) →
      genotypePosterior h t g = 0) := by
  classical
  have hZ : readMass h t (fun _ => 1) = 1 / 8 := by
    simp [readMass_eq, sum_likelihood_eq_one S Bool h hn]
  constructor
  · intro w
    simp [genotypePosterior, hZ, readMass_eq, encode_injective.eq_iff, mul_ite]
  · intro g hg
    have hne : ∀ w : Word t, encodeWord w ≠ g := fun w hw => hg ⟨w, hw⟩
    simp [genotypePosterior, readMass_eq, hne]

/-- **Preservation of every positive decision threshold.** For a normalized binary HMM with
finitely many states, suffix length `t+1` and real threshold `q > 0`, a multilocus genotype
reaches `q` in the identical-parent instance if and only if some source string reaches `q`.

Sources: Duitama et al., Theorem 1, equation (7) and Corollary 2,
https://doi.org/10.1186/1471-2105-12-S1-S53. -/
theorem posterior_threshold_iff {S : Type*} [Fintype S] {h : HMM S Bool ℝ} (hn : Normalized h)
    (t : ℕ) {q : ℝ} (hq : 0 < q) :
    (∃ g, q ≤ genotypePosterior h t g) ↔
      ∃ w : Fin (t + 1) → Bool, q ≤ likelihood h (extend t w) t := by
  obtain ⟨hon, hoff⟩ := posterior_fairPrefix hn t
  constructor
  · rintro ⟨g, hg⟩
    by_cases he : ∃ w, encodeWord w = g
    · obtain ⟨w, rfl⟩ := he
      exact ⟨w, hon w ▸ hg⟩
    · exact (hq.not_ge ((hoff g he) ▸ hg)).elim
  · rintro ⟨w, hw⟩
    exact ⟨encodeWord w, (hon w).symm ▸ hw⟩

open Cslib.MachineLearning.Sequence.CliqueWord

/-- **Clique decision reduces to a genotype posterior threshold.** Let `G` be any simple graph
on `n+1` vertices with decidable adjacency and `k` any natural number. A dosage vector in the
identical-parent marker instance of the clique HMM has posterior at least `k/Z` if and only if
`G` has a clique of exactly `k` vertices, where `Z=∑ᵥ 2^deg(v)`. This includes `k=0` and
`k>n+1`; the constructed HMM does not depend on `k` or on any clique witness.

Sources: Duitama et al., Theorem 1 and Corollary 2, https://doi.org/10.1186/1471-2105-12-S1-S53;
Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; the explicit threshold
and subcube-weighted instance are derived here. -/
theorem clique_iff_posterior {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (k : ℕ) : (∃ C, G.IsNClique k C) ↔
    ∃ g, (k : ℝ) / normalizer G ≤ genotypePosterior (cliqueHMM G) n g := by
  obtain ⟨hon, hoff⟩ := posterior_fairPrefix (normalized_cliqueHMM G) n
  have hz := normalizer_pos G
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨encodeWord (fun j => decide (j ∈ C)), ?_⟩
    rw [hon, likelihood_cliqueHMM, compatible_indicator G C hC.1, hC.2]
  · rintro ⟨g, hg⟩
    by_cases he : ∃ w, encodeWord w = g
    · obtain ⟨w, rfl⟩ := he
      rw [hon, likelihood_cliqueHMM, div_le_div_iff_of_pos_right hz] at hg
      have hk : k ≤ (compatible G w).card := by exact_mod_cast hg
      obtain ⟨C, hsub, hc⟩ := Finset.exists_subset_card_eq hk
      exact ⟨C, SimpleGraph.IsClique.subset hsub (isClique_compatible G w), hc⟩
    · rw [hoff g he, div_le_iff₀ hz, zero_mul] at hg
      have hk : k = 0 := by exact_mod_cast (le_antisymm hg (Nat.cast_nonneg k) : (k : ℝ) = 0)
      exact ⟨∅, by simp [hk]⟩

/-- **Approximation ratios transfer from genotyping to clique.** For any simple graph on
`n+1` vertices with decidable adjacency, any real factor `r ≥ 1`, and any genotype within
that factor of every genotype's posterior in the identical-parent construction, retaining
those vertex components compatible with its dosage-one suffix bits gives a clique of size
at least the clique number divided by `r` (expressed without division).

Sources: Duitama et al., Theorem 1 and equation (7), https://doi.org/10.1186/1471-2105-12-S1-S53;
Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; the explicit decoding
for the subcube-weighted graph instance is derived here. -/
theorem decode_approximate_genotype {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (r : ℝ) (hr : 1 ≤ r) (g : Fin 3 × (Fin (n + 1) → Fin 3))
    (happrox : ∀ z, genotypePosterior (cliqueHMM G) n z ≤
      r * genotypePosterior (cliqueHMM G) n g) :
    let C := compatible G (fun j => decide (g.2 j = 1))
    G.IsClique (C : Set (Fin (n + 1))) ∧ (G.cliqueNum : ℝ) ≤ r * C.card := by
  dsimp only
  refine ⟨isClique_compatible G _, ?_⟩
  obtain ⟨D, hD⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨hon, hoff⟩ := posterior_fairPrefix (normalized_cliqueHMM G) n
  have h := happrox (encodeWord fun j => decide (j ∈ D))
  rw [hon, likelihood_cliqueHMM, compatible_indicator G D hD.1, hD.2] at h
  by_cases he : ∃ w, encodeWord w = g
  · obtain ⟨w, rfl⟩ := he
    have decoded : (fun j => decide ((encodeWord w).2 j = 1)) = w := by
      funext j; cases hj : w j <;> simp [encodeWord, hj]
    rw [decoded]
    rw [hon, likelihood_cliqueHMM, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (normalizer_pos G)] at h
    exact h
  · rw [hoff g he, mul_zero, div_le_iff₀ (normalizer_pos G), zero_mul] at h
    exact h.trans (mul_nonneg (by linarith) (Nat.cast_nonneg _))

end Domains.Biology.StatisticalGenetics.HaplotypeGenotyping

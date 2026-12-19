/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.BinaryPrefix
public import CSLibExt.Computability.Complexity.Karp.CliqueComplete
public import CSLibExt.MachineLearning.Sequence.CliqueWord
public import CSLibExt.MachineLearning.Sequence.ForwardBackward
public import Domains.Biology.PopulationGenetics.DriveResistanceTransmission
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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
open WantedExt.Biology.DriveResistanceTransmissionWanted (copies)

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

/-- **Dosage from two marked haplotypes.** For a suffix of `t+1` sites, `none` denotes the
all-zero chromosome and `some w` denotes a leading one followed by `w`. Take the sitewise
sums of the two bits, including the first (marker) site.

Sources: Duitama et al., Theorem 1, equation (7), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
def diploid {t : ℕ} : Option (Fin (t + 1) → Bool) → Option (Fin (t + 1) → Bool) → Call t
  | none, none => (0, fun _ => 0)
  | some w, none | none, some w => encodeWord w
  | some v, some w => (2, fun i => copies (v i) (w i))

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
    (a : Option (Fin (t + 1) → Bool)) : ℝ :=
  likelihood (fairPrefix h)
    (Stream'.cons a.isSome (a.elim (Stream'.const false) (fun w i => extend t w i))).get (t + 1)

private theorem chromosome_none {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ) :
    chromosome h t none = 1 / 2 := by
  change likelihood (fairPrefix h) (Stream'.cons false (Stream'.const false)).get (t + 1) = _
  simpa using likelihood_fairPrefix h false (Stream'.const false) t

private theorem chromosome_some {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ)
    (w : Fin (t + 1) → Bool) :
    chromosome h t (some w) = likelihood h (extend t w) t / 2 := by
  exact likelihood_fairPrefix h true (fun i => extend t w i) t

/-- **Read-weighted genotype sum.** For a finite-state binary HMM `h` with arbitrary real
weights, a suffix of length `t+1`, and a real function on dosages, sum over ordered parental
chromosome pairs. Each summand is the product of the two chromosome weights, the likelihood
of the opposite marker reads, and the function at the pair's dosage vector. When `h` is
normalized, the chromosome weights are probabilities for two independent parental draws.

Sources: Duitama et al., equations (5)–(7), https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def readMass {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ)
    (f : Call t → ℝ) : ℝ :=
  ∑ a : Option (Fin (t + 1) → Bool), ∑ b : Option (Fin (t + 1) → Bool),
    chromosome h t a * chromosome h t b * readPair (diploid a b).1 * f (diploid a b)

private theorem readMass_eq {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (t : ℕ)
    (f : Call t → ℝ) :
    readMass h t f = (∑ w, likelihood h (extend t w) t * f (encodeWord w)) / 8 := by
  classical
  simp [readMass, Fintype.sum_option, chromosome_none, chromosome_some, diploid, readPair,
    encodeWord]
  ring_nf
  simp only [Fin.isValue, one_div]
  rw [← Finset.sum_mul]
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
    have hne : ∀ w : Fin (t + 1) → Bool, encodeWord w ≠ g := fun w hw => hg ⟨w, hw⟩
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

/-- **Exact maximum genotype probability in the reduced instance.** For a graph on `n+1`
vertices with decidable adjacency, the greatest posterior among all `n+2`-locus calls equals
the clique number divided by `Z=∑ᵥ 2^deg(v)`. The value is attained by the marker followed by
the indicator of a maximum clique. This also transfers approximations that return only a value.

Sources: Duitama et al., Theorem 1, equation (7), https://doi.org/10.1186/1471-2105-12-S1-S53;
Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; the value formula is
derived here for the subcube-weighted instance. -/
theorem maximum_genotype_probability {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    IsGreatest (Set.range (genotypePosterior (cliqueHMM G) n))
      ((G.cliqueNum : ℝ) / normalizer G) := by
  obtain ⟨hon, hoff⟩ := posterior_fairPrefix (normalized_cliqueHMM G) n
  constructor
  · obtain ⟨D, hD⟩ := G.exists_isNClique_cliqueNum
    refine ⟨encodeWord (fun j => decide (j ∈ D)), ?_⟩
    rw [hon, likelihood_cliqueHMM, compatible_indicator G D hD.1, hD.2]
  · rintro y ⟨g, rfl⟩
    by_cases he : ∃ w, encodeWord w = g
    · obtain ⟨w, rfl⟩ := he
      rw [hon, likelihood_cliqueHMM, div_le_div_iff_of_pos_right (normalizer_pos G)]
      exact_mod_cast (isClique_compatible G w).card_le_cliqueNum
    · rw [hoff g he]; positivity

/-- **Time-homogeneous parental founder-pair chain with read weights.** Given time-homogeneous
binary parental HMMs with `K` maternal and `L` paternal states and real weights, identify
state pairs with `Fin (K*L)`. Multiply the parental initial and transition weights. At `(i,j)`,
the weight of a read-likelihood vector `r` is `∑ₐ∑ᵦ eᵢ(a)eⱼ(b)r(a+b)` for binary alleles.
The parental transition and allele-emission weights do not depend on the locus; only the
observed read-likelihood vector may change. No probability law on these vectors is assumed.

Sources: Duitama et al., equations (5), (8)–(10) and Posterior decoding algorithm,
https://doi.org/10.1186/1471-2105-12-S1-S53; time-homogeneous specialization. -/
noncomputable def founderPairs {K L : ℕ} (M : HMM (Fin K) Bool ℝ) (N : HMM (Fin L) Bool ℝ) :
    HMM (Fin (K * L)) (Fin 3 → ℝ) ℝ where
  init s := M.init (finProdFinEquiv.symm s).1 * N.init (finProdFinEquiv.symm s).2
  trans s u := M.trans (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm u).1 *
    N.trans (finProdFinEquiv.symm s).2 (finProdFinEquiv.symm u).2
  emit s r := ∑ a : Bool, ∑ b : Bool,
    M.emit (finProdFinEquiv.symm s).1 a * N.emit (finProdFinEquiv.symm s).2 b * r (copies a b)

/-- **Restricting the dosage at a single site.** For an arbitrary stream of real read
likelihoods, a natural site `i` and dosage `d`, keep each likelihood except at `i`,
where every dosage different from `d` receives weight zero.

Sources: Duitama et al., Posterior decoding algorithm, Step 1,
https://doi.org/10.1186/1471-2105-12-S1-S53; likelihood mask derived here. -/
def restrictSite (r : ℕ → Fin 3 → ℝ) (i : ℕ) (d : Fin 3) : ℕ → Fin 3 → ℝ :=
  fun j e => if j = i ∧ e ≠ d then 0 else r j e

/-- **One-site genotype posterior.** Given two finite time-homogeneous binary parental HMMs,
site `t`, `k` further loci, read-likelihood vectors `r`, and dosage `d`, divide the likelihood
with `d` imposed at `t` by the unrestricted likelihood, both through site `t+k`. With
normalized models, genuine read likelihoods, and positive evidence, this is the conditional
probability that the dosage at `t` is `d`. As a real expression it is zero at zero evidence.

Sources: Duitama et al., Posterior decoding algorithm, Step 1,
https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def sitePosterior {K L : ℕ} (M : HMM (Fin K) Bool ℝ) (N : HMM (Fin L) Bool ℝ)
    (r : ℕ → Fin 3 → ℝ) (t k : ℕ) (d : Fin 3) : ℝ :=
  likelihood (founderPairs M N) (restrictSite r t d) (t + k) /
    likelihood (founderPairs M N) r (t + k)

/-- **Read weight by founder-pair tables.** For finite time-homogeneous parental chains with
real weights, read-likelihood vectors `r`, site `t` and `k` further sites, form the two
tables at `t` and sum their entrywise products over the `K*L` founder pairs. Each table is
constructed once, outside the sum; no genotype strings are enumerated.

Sources: Duitama et al., Posterior decoding algorithm, equations (8)–(15),
https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def tableEvidence {K L : ℕ} (M : HMM (Fin K) Bool ℝ) (N : HMM (Fin L) Bool ℝ)
    (r : ℕ → Fin 3 → ℝ) (t k : ℕ) : ℝ :=
  let a := forwardTab r (founderPairs M N) t
  let b := backwardTab r (founderPairs M N) k t
  ∑ s : Fin (K * L), a[s] * b[s]

private theorem tableEvidence_eq {K L : ℕ} (M : HMM (Fin K) Bool ℝ) (N : HMM (Fin L) Bool ℝ)
    (r : ℕ → Fin 3 → ℝ) (t k : ℕ) :
    tableEvidence M N r t k = likelihood (founderPairs M N) r (t + k) := by
  rw [likelihood_eq_sum_forward_mul_backward]
  simp only [tableEvidence, forwardTab_get, backwardTab_get]

/-- **Single-site posterior decoding by forward–backward tables.** For finite, time-homogeneous
binary parental HMMs, arbitrary real read-likelihood vectors, a site `t`, `k` further sites
and dosage `d`, the site posterior is the ratio of restricted and unrestricted table sums.
Both tables use the same parental transition and allele-emission weights at every locus, but
read likelihoods may vary by locus. The identity does not require positive parameters. For a
probability interpretation the parental models are normalized, the read weights are their
conditional likelihoods, and the unrestricted evidence is positive.

Sources: Duitama et al., Posterior decoding algorithm, equations (8)–(15),
https://doi.org/10.1186/1471-2105-12-S1-S53. -/
theorem sitePosterior_eq_tables {K L : ℕ} (M : HMM (Fin K) Bool ℝ) (N : HMM (Fin L) Bool ℝ)
    (r : ℕ → Fin 3 → ℝ) (t k : ℕ) (d : Fin 3) :
    sitePosterior M N r t k d = tableEvidence M N (restrictSite r t d) t k /
      tableEvidence M N r t k := by
  simp only [sitePosterior, tableEvidence_eq]

/-- **Posterior-decoded site.** For finite time-homogeneous binary parental HMMs, read
likelihoods through site `t+k`, and query site `t`, choose the first of the three dosages
maximizing its forward–backward table ratio. At zero evidence all three ratios are zero.

Sources: Duitama et al., Posterior decoding algorithm, Steps 1–2,
https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def posteriorCall {K L : ℕ} (M : HMM (Fin K) Bool ℝ) (N : HMM (Fin L) Bool ℝ)
    (r : ℕ → Fin 3 → ℝ) (t k : ℕ) : Fin 3 :=
  argmaxFin fun d => tableEvidence M N (restrictSite r t d) t k / tableEvidence M N r t k

/-- **The decoded dosage maximizes its single-site posterior.** For finite time-homogeneous
binary parental HMMs, read likelihoods, site `t`, and `k` further loci, no dosage has a larger
totalized single-site posterior than the dosage returned by the table decoder. This does not
claim that combining calls at different sites maximizes the joint posterior.

Sources: Duitama et al., Posterior decoding algorithm, Steps 1–2,
https://doi.org/10.1186/1471-2105-12-S1-S53. -/
theorem sitePosterior_le_call {K L : ℕ} (M : HMM (Fin K) Bool ℝ) (N : HMM (Fin L) Bool ℝ)
    (r : ℕ → Fin 3 → ℝ) (t k : ℕ) (d : Fin 3) :
    sitePosterior M N r t k d ≤ sitePosterior M N r t k (posteriorCall M N r t k) := by
  simp only [sitePosterior_eq_tables, posteriorCall]
  exact le_argmaxFin (fun i : Fin 3 =>
    tableEvidence M N (restrictSite r t i) t k / tableEvidence M N r t k) d

open Cslib.Complexity.Karp

/-- **Posterior threshold in the graph-parameterized subfamily.** Parse the standard unary
threshold and vertex count and one bit per unordered pair. For positive vertex count those
bits specify the fair-emission neighbors, hence the identical parental clique models. Accept
if a genotype reaches the threshold numerator divided by the model normalizer. Malformed
strings are rejected; for the empty graph the only accepted threshold numerator is zero.
This is a compact encoding of the constructed subfamily, not a general HMM table encoding.

Sources: Duitama et al., Theorem 1 and Corollary 2, https://doi.org/10.1186/1471-2105-12-S1-S53;
Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; encoding derived here. -/
noncomputable def encodedGenotypeThreshold : Cslib.Complexity.DecisionProblem := by
  classical
  exact kgDec fun n k => match n with
    | 0 => fun _ => k = 0
    | t + 1 => fun G => ∃ g, (k : ℝ) / normalizer G ≤ genotypePosterior (cliqueHMM G) t g

/-- **NP-hardness of the graph-parameterized genotype threshold language.** Every binary
language in NP has a polynomial-time many-one reduction to the identical-parent genotype
decision problem encoded by a unary threshold numerator, unary vertex count, and a symmetric
fair-emission mask stored by unordered pairs. Malformed strings reject; with no vertices the
threshold is attainable exactly for numerator zero. The identity on these parameter strings
preserves the answer to CLIQUE. This does not assert a time bound for expanding a compact
parameter string into a different serialization of full rational tables.

Sources: Duitama et al., Corollary 2, https://doi.org/10.1186/1471-2105-12-S1-S53; Karp,
Reducibility among combinatorial problems (1972); the compact encoding is derived here. -/
theorem encodedGenotypeThreshold_npHard : Cslib.Complexity.NPHard encodedGenotypeThreshold := by
  classical
  have eqn : encodedGenotypeThreshold = cliqueDec := by
    unfold encodedGenotypeThreshold cliqueDec
    apply congrArg kgDec
    funext n k G
    apply propext
    cases n with
    | zero =>
      constructor
      · rintro rfl; exact ⟨∅, by simp⟩
      · rintro ⟨s, hs⟩
        have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun v => Fin.elim0 v
        simpa [he] using hs.2.symm
    | succ t => exact (clique_iff_posterior G k).symm
  rw [eqn]
  exact cliqueDec_npHard

end Domains.Biology.StatisticalGenetics.HaplotypeGenotyping

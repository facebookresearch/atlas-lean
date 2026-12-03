/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.AffineProductLogConcave
public import MathlibExt.Probability.Statistics.MultipleTesting.PosteriorExpectedFDR
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-time likelihood and posterior FDR control for somatic variant calls

Köster, Dijkstra, Marschall and Schönhuth (Varlociraptor, Genome Biology 2020) model the read pairs
at one candidate variant locus as follows. `θh, θc ∈ [0, 1]` are the variant's allele frequencies
among healthy and cancer genome copies, `β ∈ {0, 1/2, 1}` is the strand bias (`StrandBias`), and
`α` is the tumour purity. The healthy sample gives read pairs `Z^h_1, …, Z^h_k` and the tumour
sample `Z^t_1, …, Z^t_l`. Each read pair has latent indicators `ω ~ Bernoulli(π)` (correctly mapped,
Eq. 9) and `ξ ~ Bernoulli(ρ)` (carries the variant, Eq. 10), with `ρ = θh τ` for a healthy read and
`ρ = θt τ = (α θc + (1 - α) θh) τ` for a tumour read (Eqs. 8, 15), where `τ` is the sampling
probability of a variant-carrying fragment. Given `(ω, ξ)` the read pair `Z = (R, S)` has
likelihood `p s(β)` (mapped, variant), `a / 3` (mapped, reference) or `o / 3` (mismapped)
(Eqs. 11, 33–36): `p, a, o` are the likelihoods of the read data under the variant haplotype, the
reference haplotype and another locus, `s(β) = P(S | ω = ξ = 1, β)` is the strand table of
Eq. (34) (`strandLikelihood`), and `1 / 3` is the strand probability of a read that does not carry
the variant (Eq. 36).

## Main results

* `readFactor_eq_sum_latent`, `likelihood_eq_sum_latent` (Theorem 3 (i), (ii), Eqs. 37–38): the
  sum over all `4 ^ (k + l)` latent configurations (`card_latentConfig`) of the joint likelihood
  equals the product over read pairs of the three-term factors
  `π (ρ p s + (1 - ρ) a / 3) + (1 - π) o / 3`.
* `eval_likelihoodTerm`, `ops_likelihoodTerm` (Theorem 1, Corollary 1): an explicit arithmetic
  term evaluates the likelihood with exactly `14 k + 22 l + 1` additions, subtractions,
  multiplications and divisions, at every parameter value.
* `likelihood_logConcave` (Theorem 2): for fixed `θh, β`, `θc ↦ log L` is strictly concave on the
  set `I` where every tumour factor is positive (an interval), the likelihood is log-concave on
  `[0, 1]` in the multiplicative form, and it has a unique maximizer on `[0, 1]`.
* `posterior_fdr_control`: the posterior expected false discovery rate of a call set and its
  largest controlled call set, from `MathlibExt.Probability.Statistics.MultipleTesting`.
* `linear_time_likelihood_and_posterior_fdr_control`: all of the above together.

## Conventions

* The tumour factor uses the sampling probability `τ` of the read for both cancer and healthy
  genome copies in the tumour sample, as in Eq. (15).
* Empty products are `1` (`k = 0` or `l = 0`).
* Lean's `Real.log 0 = 0` is not used at zeros of the likelihood: concavity of `log L` is stated
  on `I`, and on `[0, 1]` log-concavity is stated multiplicatively.

## References

* J. Köster, L. J. Dijkstra, T. Marschall, A. Schönhuth, *Varlociraptor: enhancing sensitivity and
  controlling false discovery rate in somatic indel discovery*, Genome Biology 21 (2020), 98,
  <https://doi.org/10.1186/s13059-020-01993-6> (PMC7187499): "Foundation of the approach"
  (Eq. 1, Theorem 1, Eq. 6, Theorem 2, "False discovery rate control") and Methods
  ("The model", Eqs. 8–11, 14–15; "Strand bias: technical details", Eqs. 33–36; "Statements",
  Theorem 3, Eqs. 37–39, Corollary 1).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.SomaticVariantLikelihood

open Finset MathlibExt.Analysis.Convex.AffineProductLogConcave
  MathlibExt.Probability.Statistics.MultipleTesting

/-! ### Strand bias and read pairs -/

/-- The strand bias `β ∈ {0, 1/2, 1}` of a locus: the probability that a read pair carrying the
variant has its variant-associated end on the forward strand. `β = 0` and `β = 1` (evidence only on
the reverse, resp. forward, strand) indicate artifacts; `β = 1/2` is no strand bias. -/
inductive StrandBias
  /-- `β = 0`: variant evidence only on reverse-strand ends. -/
  | reverseOnly
  /-- `β = 1/2`: no strand bias. -/
  | unbiased
  /-- `β = 1`: variant evidence only on forward-strand ends. -/
  | forwardOnly
  deriving DecidableEq

/-- The numerical value `0`, `1/2`, `1` of a strand bias. -/
noncomputable def StrandBias.value : StrandBias → ℝ
  | .reverseOnly => 0
  | .unbiased => 1 / 2
  | .forwardOnly => 1

/-- The observed strand `S ∈ {−, +, ±}` of the end(s) of a read pair associated with the variant:
the reverse end, the forward end, or both ends of a self-overlapping pair. -/
inductive Strand
  /-- `S = −`. -/
  | reverse
  /-- `S = +`. -/
  | forward
  /-- `S = ±`. -/
  | both
  deriving DecidableEq

/-- The strand likelihood `P(S | ω = 1, ξ = 1, β)` of Eq. (34), where `q₁` and `q₂ = 1 - q₁` are the
probabilities that one, resp. both, ends of a selected read pair overlap the locus:
`1` if `(S, β) = (+, 1)` or `(−, 0)`; `q₁ / 2` if `S ≠ ±` and `β = 1/2`; `q₂` if `S = ±` and
`β = 1/2`; `0` otherwise. -/
noncomputable def strandLikelihood (q₁ : ℝ) : Strand → StrandBias → ℝ
  | .forward, .forwardOnly => 1
  | .reverse, .reverseOnly => 1
  | .forward, .unbiased => q₁ / 2
  | .reverse, .unbiased => q₁ / 2
  | .both, .unbiased => 1 - q₁
  | _, _ => 0

/-- For each strand bias, the strand table of Eq. (34) sums to one over `S ∈ {−, +, ±}`. -/
theorem strandLikelihood_sum (q₁ : ℝ) (β : StrandBias) :
    strandLikelihood q₁ .reverse β + strandLikelihood q₁ .forward β +
      strandLikelihood q₁ .both β = 1 := by
  cases β <;> simp [strandLikelihood]

/-- The strand table of Eq. (34) is nonnegative for `q₁ ∈ [0, 1]`. -/
theorem strandLikelihood_nonneg {q₁ : ℝ} (hq₁ : q₁ ∈ Set.Icc 0 1) (S : Strand) (β : StrandBias) :
    0 ≤ strandLikelihood q₁ S β := by
  obtain ⟨h0, h1⟩ := hq₁
  cases S <;> cases β <;> simp [strandLikelihood] <;> linarith

/-- The data of one read pair at the locus: the probability `π ∈ [0, 1]` that it is correctly
mapped (from its mapping quality, Eq. 9), the sampling probability `τ ∈ [0, 1]` that a fragment from
a variant-carrying genome copy is aligned there (Eq. 10), the nonnegative likelihoods `p`, `a`, `o`
of its read data under the variant haplotype, the reference haplotype and another locus
(Eqs. 11–13, computed once by a pair hidden Markov model), and its observed strand `S`. -/
structure ReadPair where
  /-- `π`: probability that the read pair is correctly mapped. -/
  mapProb : ℝ
  /-- `τ`: sampling probability of a variant-carrying fragment. -/
  sampProb : ℝ
  /-- `p`: likelihood of the read data under the variant haplotype. -/
  varLik : ℝ
  /-- `a`: likelihood of the read data under the reference haplotype. -/
  refLik : ℝ
  /-- `o`: likelihood of the read data if it stems from another locus. -/
  otherLik : ℝ
  /-- `S`: observed strand of the variant-associated end(s). -/
  strand : Strand
  mapProb_mem : mapProb ∈ Set.Icc (0 : ℝ) 1
  sampProb_mem : sampProb ∈ Set.Icc (0 : ℝ) 1
  varLik_nonneg : 0 ≤ varLik
  refLik_nonneg : 0 ≤ refLik
  otherLik_nonneg : 0 ≤ otherLik

/-! ### Read factors and the latent-variable marginalization (Theorem 3) -/

/-- The likelihood of one read pair with mapping probability `π`, variant-carrying probability
`ρ = P(ξ = 1)`, read likelihoods `p, a, o` and strand likelihood `s`:
`π (ρ p s + (1 - ρ) a / 3) + (1 - π) o / 3` (Eq. 38, with `ρ = θh τ` for a healthy read). -/
noncomputable def readFactor (π ρ p s a o : ℝ) : ℝ :=
  π * (ρ * p * s + (1 - ρ) * (a / 3)) + (1 - π) * (o / 3)

/-- The latent law `P(ω, ξ) = P(ω) P(ξ)` with `ω ~ Bernoulli(π)` and `ξ ~ Bernoulli(ρ)` independent
(Eqs. 9–10, 14–15), at `ω, ξ ∈ {false, true}`. -/
def latentProb (π ρ : ℝ) (ω ξ : Bool) : ℝ :=
  (if ω then π else 1 - π) * (if ξ then ρ else 1 - ρ)

/-- The likelihood `P(Z | ω, ξ, β)` of a read pair `Z = (R, S)` given its latent indicators: `p s`
if `ω = ξ = 1`, `a / 3` if `ω = 1, ξ = 0`, and `o / 3` if `ω = 0` (Eqs. 11, 33–36). -/
noncomputable def emission (p s a o : ℝ) (ω ξ : Bool) : ℝ :=
  if ω then (if ξ then p * s else a / 3) else o / 3

/-- **Theorem 3 (ii), one read pair.** Marginalizing the latent pair `(ω, ξ) ∈ {0, 1}²` gives the
three-term read likelihood: for all real `π, ρ, p, s, a, o`,
`∑_{ω, ξ} P(Z | ω, ξ, β) P(ω, ξ) = π (ρ p s + (1 - ρ) a / 3) + (1 - π) o / 3`; the two
configurations with `ω = 0` merge into the mismapping term.

Source: Köster et al., Genome Biology 21 (2020), 98, Methods, "Statements", Theorem 3 (ii),
Eqs. (37)–(38). -/
theorem readFactor_eq_sum_latent (π ρ p s a o : ℝ) :
    readFactor π ρ p s a o = ∑ ω : Bool, ∑ ξ : Bool, emission p s a o ω ξ * latentProb π ρ ω ξ := by
  simp only [Fintype.sum_bool, emission, latentProb, ↓reduceIte, Bool.false_eq_true, readFactor]
  ring

/-- The likelihood `P(Z^h_i | θh, β)` of a healthy read pair: its read factor with variant-carrying
probability `ρ = θh τ` and strand likelihood `s(β)` from Eq. (34) (Eq. 38). -/
noncomputable def healthyFactor (q₁ : ℝ) (r : ReadPair) (θh : ℝ) (β : StrandBias) : ℝ :=
  readFactor r.mapProb (θh * r.sampProb) r.varLik (strandLikelihood q₁ r.strand β) r.refLik
    r.otherLik

/-- The likelihood `P(Z^t_j | θh, θc, β)` of a tumour read pair at purity `α`: its read factor
`π (ρ p s(β) + (1 - ρ) a / 3) + (1 - π) o / 3` with variant-carrying probability
`ρ = θt τ = (α θc + (1 - α) θh) τ` (Eqs. 8, 15) and strand likelihood `s(β)` from Eq. (34). -/
noncomputable def tumourFactor (q₁ α : ℝ) (r : ReadPair) (θh θc : ℝ) (β : StrandBias) : ℝ :=
  readFactor r.mapProb ((α * θc + (1 - α) * θh) * r.sampProb) r.varLik
    (strandLikelihood q₁ r.strand β) r.refLik r.otherLik

variable {k l : ℕ}

/-- The likelihood `L(θh, θc, β | Z^h, Z^t) = ∏ᵢ P(Z^h_i | θh, β) ∏ⱼ P(Z^t_j | θh, θc, β)` (Eq. 1,
Theorem 3 (i)) of `k` healthy and `l` tumour read pairs, at strand-overlap probability `q₁` and
purity `α`. -/
noncomputable def likelihood (q₁ α : ℝ) (hs : Fin k → ReadPair) (ts : Fin l → ReadPair)
    (θh θc : ℝ) (β : StrandBias) : ℝ :=
  (∏ i, healthyFactor q₁ (hs i) θh β) * ∏ j, tumourFactor q₁ α (ts j) θh θc β

/-- The tumour factor is a purity mixture of two healthy-type factors with the same read data:
`P(Z^t | θh, θc, β) = α f(θc) + (1 - α) f(θh)`, where `f(θ)` is the read factor with
`ρ = θ τ`; this is the cancer-copy/healthy-copy decomposition of Eq. (39). -/
theorem tumourFactor_eq_mixture (q₁ α : ℝ) (r : ReadPair) (θh θc : ℝ) (β : StrandBias) :
    tumourFactor q₁ α r θh θc β =
      α * healthyFactor q₁ r θc β + (1 - α) * healthyFactor q₁ r θh β := by
  unfold tumourFactor healthyFactor readFactor
  ring

/-- A latent configuration of all read pairs: `(ω, ξ)` for each of the `k` healthy and `l` tumour
read pairs. -/
abbrev LatentConfig (k l : ℕ) : Type := (Fin k → Bool × Bool) × (Fin l → Bool × Bool)

/-- There are `4 ^ (k + l)` latent configurations, the number of terms of the naive
marginalization. -/
theorem card_latentConfig (k l : ℕ) : Fintype.card (LatentConfig k l) = 4 ^ (k + l) := by
  simp [Fintype.card_prod, pow_add]

/-- The joint likelihood `P(Z^h_i | ω, ξ, β) P(ω, ξ)` of one healthy read pair and its latent pair
`c = (ω, ξ)`: `emission p s(β) a o ω ξ * latentProb π ρ ω ξ` with `ρ = θh τ`, that is,
`p s(β) π ρ` at `(ω, ξ) = (1, 1)`, `(a / 3) π (1 - ρ)` at `(1, 0)`, `(o / 3) (1 - π) ρ` at `(0, 1)`
and `(o / 3) (1 - π) (1 - ρ)` at `(0, 0)`. -/
noncomputable def healthyJoint (q₁ : ℝ) (r : ReadPair) (θh : ℝ) (β : StrandBias)
    (c : Bool × Bool) : ℝ :=
  emission r.varLik (strandLikelihood q₁ r.strand β) r.refLik r.otherLik c.1 c.2 *
    latentProb r.mapProb (θh * r.sampProb) c.1 c.2

/-- The joint likelihood `P(Z^t_j | ω, ξ, β) P(ω, ξ)` of one tumour read pair and its latent pair
`c = (ω, ξ)`: `emission p s(β) a o ω ξ * latentProb π ρ ω ξ` with `ρ = (α θc + (1 - α) θh) τ`,
that is, `p s(β) π ρ` at `(ω, ξ) = (1, 1)`, `(a / 3) π (1 - ρ)` at `(1, 0)`, `(o / 3) (1 - π) ρ`
at `(0, 1)` and `(o / 3) (1 - π) (1 - ρ)` at `(0, 0)`. -/
noncomputable def tumourJoint (q₁ α : ℝ) (r : ReadPair) (θh θc : ℝ) (β : StrandBias)
    (c : Bool × Bool) : ℝ :=
  emission r.varLik (strandLikelihood q₁ r.strand β) r.refLik r.otherLik c.1 c.2 *
    latentProb r.mapProb ((α * θc + (1 - α) * θh) * r.sampProb) c.1 c.2

/-- The sum over all latent configurations `c = (c^h, c^t) : LatentConfig k l` (there are
`4 ^ (k + l)`, `card_latentConfig`) of the product of the per-read joint likelihoods,
`∑_c (∏ᵢ healthyJoint q₁ (Z^h_i) θh β (c^h_i)) (∏ⱼ tumourJoint q₁ α (Z^t_j) θh θc β (c^t_j))`:
the marginal likelihood of the data when the read pairs and their latent pairs are conditionally
independent given `(θh, θc, β)`. -/
noncomputable def latentSumLikelihood (q₁ α : ℝ) (hs : Fin k → ReadPair) (ts : Fin l → ReadPair)
    (θh θc : ℝ) (β : StrandBias) : ℝ :=
  ∑ c : LatentConfig k l,
    (∏ i, healthyJoint q₁ (hs i) θh β (c.1 i)) * ∏ j, tumourJoint q₁ α (ts j) θh θc β (c.2 j)

/-- **Theorem 3 (i), (ii): factorization.** For all real `q₁, α, θh, θc` and every strand bias,
the marginal likelihood of `k` healthy and `l` tumour read pairs, summed over all `4 ^ (k + l)`
latent configurations of the conditionally independent read pairs, equals the product
`∏ᵢ P(Z^h_i | θh, β) ∏ⱼ P(Z^t_j | θh, θc, β)` of the three-term read factors (Eqs. 1, 37–38).

Source: Köster et al., Genome Biology 21 (2020), 98, Methods, "Statements", Theorem 3 and
Eqs. (37)–(39); "Foundation of the approach", Eq. (1). -/
theorem likelihood_eq_sum_latent (q₁ α : ℝ) (hs : Fin k → ReadPair) (ts : Fin l → ReadPair)
    (θh θc : ℝ) (β : StrandBias) :
    likelihood q₁ α hs ts θh θc β = latentSumLikelihood q₁ α hs ts θh θc β := by
  classical
  have hpair : ∀ (f : Bool × Bool → ℝ), ∑ c, f c = ∑ ω : Bool, ∑ ξ : Bool, f (ω, ξ) :=
    fun f => Fintype.sum_prod_type f
  have hH : ∀ i, healthyFactor q₁ (hs i) θh β = ∑ c, healthyJoint q₁ (hs i) θh β c := fun i => by
    rw [hpair, healthyFactor, readFactor_eq_sum_latent]
    rfl
  have hT : ∀ j, tumourFactor q₁ α (ts j) θh θc β = ∑ c, tumourJoint q₁ α (ts j) θh θc β c :=
    fun j => by
      rw [hpair, tumourFactor, readFactor_eq_sum_latent]
      rfl
  unfold likelihood latentSumLikelihood
  simp_rw [hH, hT]
  rw [Fintype.sum_prod_type]
  simp only
  rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum]

/-! ### Linear-time evaluation (Theorem 1, Corollary 1) -/

/-- Arithmetic terms over real literals: the cost model for evaluating the likelihood. A term's
`ops` counts its additions, subtractions, multiplications and divisions; literals are free. -/
inductive ArithTerm : Type
  /-- A real literal: a parameter or an input value. -/
  | lit : ℝ → ArithTerm
  /-- Addition. -/
  | add : ArithTerm → ArithTerm → ArithTerm
  /-- Subtraction. -/
  | sub : ArithTerm → ArithTerm → ArithTerm
  /-- Multiplication. -/
  | mul : ArithTerm → ArithTerm → ArithTerm
  /-- Division. -/
  | div : ArithTerm → ArithTerm → ArithTerm

namespace ArithTerm

/-- The real value of a term. -/
noncomputable def eval : ArithTerm → ℝ
  | lit x => x
  | add s t => s.eval + t.eval
  | sub s t => s.eval - t.eval
  | mul s t => s.eval * t.eval
  | div s t => s.eval / t.eval

/-- The number of arithmetic operations (`+`, `-`, `*`, `/`) a term performs. -/
def ops : ArithTerm → ℕ
  | lit _ => 0
  | add s t => s.ops + t.ops + 1
  | sub s t => s.ops + t.ops + 1
  | mul s t => s.ops + t.ops + 1
  | div s t => s.ops + t.ops + 1

/-- The running product `t₁ * (t₂ * (⋯ * (tₙ * 1)))` of a list of terms: the evaluation
recurrence `L₀ = 1`, `Lₘ₊₁ = tₘ₊₁ Lₘ`. -/
def prod : List ArithTerm → ArithTerm
  | [] => lit 1
  | t :: ts => mul t (prod ts)

/-- The running product evaluates to the product of the values. -/
theorem eval_prod (ts : List ArithTerm) : (prod ts).eval = (ts.map eval).prod := by
  induction ts with
  | nil => simp [prod, eval]
  | cons t ts ih => simp [prod, eval, ih]

/-- The running product costs the operations of its factors plus one multiplication per factor. -/
theorem ops_prod (ts : List ArithTerm) : (prod ts).ops = (ts.map ops).sum + ts.length := by
  induction ts with
  | nil => simp [prod, ops]
  | cons t ts ih =>
    simp only [prod, ops, ih, List.map_cons, List.sum_cons, List.length_cons]
    ring

end ArithTerm

open ArithTerm

/-- The term `π (ρ p s + (1 - ρ) a / 3) + (1 - π) o / 3` of a read factor, built from the terms of
its inputs. -/
def readFactorTerm (π ρ p s a o : ArithTerm) : ArithTerm :=
  add (mul π (add (mul (mul ρ p) s) (mul (sub (lit 1) ρ) (div a (lit 3)))))
    (mul (sub (lit 1) π) (div o (lit 3)))

/-- The term of a healthy read factor: `ρ = θh * τ`; the read inputs `π, τ, p, a, o` and the
strand likelihood `s(β)` (a lookup in the table of Eq. 34) are literals. -/
noncomputable def healthyTerm (q₁ : ℝ) (r : ReadPair) (θh : ℝ) (β : StrandBias) : ArithTerm :=
  readFactorTerm (lit r.mapProb) (mul (lit θh) (lit r.sampProb)) (lit r.varLik)
    (lit (strandLikelihood q₁ r.strand β)) (lit r.refLik) (lit r.otherLik)

/-- The term of a tumour read factor: `ρ = (α * θc + (1 - α) * θh) * τ`. -/
noncomputable def tumourTerm (q₁ α : ℝ) (r : ReadPair) (θh θc : ℝ) (β : StrandBias) :
    ArithTerm :=
  readFactorTerm (lit r.mapProb)
    (mul (add (mul (lit α) (lit θc)) (mul (sub (lit 1) (lit α)) (lit θh))) (lit r.sampProb))
    (lit r.varLik) (lit (strandLikelihood q₁ r.strand β)) (lit r.refLik) (lit r.otherLik)

/-- The term evaluating the likelihood: the running product of the `k` healthy factors times the
running product of the `l` tumour factors. -/
noncomputable def likelihoodTerm (q₁ α : ℝ) (hs : Fin k → ReadPair) (ts : Fin l → ReadPair)
    (θh θc : ℝ) (β : StrandBias) : ArithTerm :=
  mul (ArithTerm.prod (List.ofFn fun i => healthyTerm q₁ (hs i) θh β))
    (ArithTerm.prod (List.ofFn fun j => tumourTerm q₁ α (ts j) θh θc β))

/-- **Theorem 1 (value).** The term `likelihoodTerm` evaluates to `L(θh, θc, β | Z^h, Z^t)` at every
parameter value.

Source: Köster et al., Genome Biology 21 (2020), 98, "Foundation of the approach", Theorem 1;
Methods, "Statements", Corollary 1. -/
theorem eval_likelihoodTerm (q₁ α : ℝ) (hs : Fin k → ReadPair) (ts : Fin l → ReadPair)
    (θh θc : ℝ) (β : StrandBias) :
    (likelihoodTerm q₁ α hs ts θh θc β).eval = likelihood q₁ α hs ts θh θc β := by
  simp only [likelihoodTerm, eval, eval_prod, List.map_ofFn, List.prod_ofFn, likelihood]
  congr 1

/-- **Theorem 1 (cost), Corollary 1: linear time.** For every parameter value, the term evaluating
`L(θh, θc, β | Z^h, Z^t)` performs exactly `14 k + 22 l + 1` arithmetic operations on `k` healthy
and `l` tumour read pairs (each healthy factor costs `13`, each tumour factor `21`, one
multiplication per factor accumulates the product, and one more joins the two products), so the
likelihood is evaluated in `O(k + l)` arithmetic operations once the per-read inputs are computed.

Source: Köster et al., Genome Biology 21 (2020), 98, "Foundation of the approach", Theorem 1;
Methods, "Statements", Corollary 1. -/
theorem ops_likelihoodTerm (q₁ α : ℝ) (hs : Fin k → ReadPair) (ts : Fin l → ReadPair)
    (θh θc : ℝ) (β : StrandBias) :
    (likelihoodTerm q₁ α hs ts θh θc β).ops = 14 * k + 22 * l + 1 := by
  simp only [likelihoodTerm, ops, ops_prod, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
  simp [healthyTerm, tumourTerm, readFactorTerm, ops]
  ring

/-! ### Log-concavity in the cancer allele frequency (Theorem 2) -/

/-- A read factor is nonnegative when `π, ρ ∈ [0, 1]` and `p, s, a, o ≥ 0`. -/
theorem readFactor_nonneg {π ρ p s a o : ℝ} (hπ : π ∈ Set.Icc 0 1) (hρ : ρ ∈ Set.Icc 0 1)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (ha : 0 ≤ a) (ho : 0 ≤ o) : 0 ≤ readFactor π ρ p s a o := by
  obtain ⟨hπ0, hπ1⟩ := hπ
  obtain ⟨hρ0, hρ1⟩ := hρ
  have h1 : 0 ≤ 1 - π := by linarith
  have h2 : 0 ≤ 1 - ρ := by linarith
  unfold readFactor
  positivity

/-- The variant-carrying probability `(α θc + (1 - α) θh) τ` of a tumour read pair lies in `[0, 1]`
when `α, θh, θc, τ ∈ [0, 1]`. -/
theorem tumourCarrying_mem {α θh θc τ : ℝ} (hα : α ∈ Set.Icc 0 1) (hθh : θh ∈ Set.Icc 0 1)
    (hθc : θc ∈ Set.Icc 0 1) (hτ : τ ∈ Set.Icc 0 1) :
    (α * θc + (1 - α) * θh) * τ ∈ Set.Icc 0 1 := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hh0, hh1⟩ := hθh
  obtain ⟨hc0, hc1⟩ := hθc
  obtain ⟨hτ0, hτ1⟩ := hτ
  have h1 : 0 ≤ 1 - α := by linarith
  have hm0 : 0 ≤ α * θc + (1 - α) * θh := by positivity
  have hm1 : α * θc + (1 - α) * θh ≤ 1 := by nlinarith
  exact ⟨by positivity, by nlinarith⟩

/-- Tumour factors are nonnegative for `q₁, α, θh, θc ∈ [0, 1]`. -/
theorem tumourFactor_nonneg {q₁ α θh θc : ℝ} (hq₁ : q₁ ∈ Set.Icc 0 1) (hα : α ∈ Set.Icc 0 1)
    (hθh : θh ∈ Set.Icc 0 1) (hθc : θc ∈ Set.Icc 0 1) (r : ReadPair) (β : StrandBias) :
    0 ≤ tumourFactor q₁ α r θh θc β :=
  readFactor_nonneg r.mapProb_mem (tumourCarrying_mem hα hθh hθc r.sampProb_mem) r.varLik_nonneg
    (strandLikelihood_nonneg hq₁ _ _) r.refLik_nonneg r.otherLik_nonneg

/-- The slope `π τ α (p s(β) - a / 3)` of a tumour factor in `θc`. -/
noncomputable def tumourSlope (q₁ α : ℝ) (r : ReadPair) (β : StrandBias) : ℝ :=
  r.mapProb * r.sampProb * α * (r.varLik * strandLikelihood q₁ r.strand β - r.refLik / 3)

/-- **Each tumour factor is affine in `θc`:**
`P(Z^t | θh, θc, β) = P(Z^t | θh, 0, β) + π τ α (p s(β) - a / 3) θc`. -/
theorem tumourFactor_eq_affine (q₁ α : ℝ) (r : ReadPair) (θh θc : ℝ) (β : StrandBias) :
    tumourFactor q₁ α r θh θc β =
      tumourFactor q₁ α r θh 0 β + tumourSlope q₁ α r β * θc := by
  unfold tumourFactor tumourSlope readFactor
  ring

/-- The set `I = {θc ∈ [0, 1] | P(Z^t_j | θh, θc, β) > 0 for j = 1, …, l}` of Eq. (7). -/
def tumourPositivitySet (q₁ α : ℝ) (ts : Fin l → ReadPair) (θh : ℝ) (β : StrandBias) : Set ℝ :=
  {θc ∈ Set.Icc 0 1 | ∀ j, 0 < tumourFactor q₁ α (ts j) θh θc β}

/-- `I` is the positivity set of the affine tumour factors on `[0, 1]`. -/
theorem tumourPositivitySet_eq (q₁ α : ℝ) (ts : Fin l → ReadPair) (θh : ℝ) (β : StrandBias) :
    tumourPositivitySet q₁ α ts θh β =
      positivitySet (fun j => tumourFactor q₁ α (ts j) θh 0 β)
        (fun j => tumourSlope q₁ α (ts j) β) (Set.Icc 0 1) := by
  ext θc
  simp only [tumourPositivitySet, positivitySet, Set.mem_ofPred_eq, ← tumourFactor_eq_affine]

/-- The likelihood in `θc` is the healthy-sample likelihood times a product of affine functions. -/
theorem likelihood_eq_mul_affineProd (q₁ α : ℝ) (hs : Fin k → ReadPair) (ts : Fin l → ReadPair)
    (θh θc : ℝ) (β : StrandBias) :
    likelihood q₁ α hs ts θh θc β =
      (∏ i, healthyFactor q₁ (hs i) θh β) *
        affineProd (fun j => tumourFactor q₁ α (ts j) θh 0 β)
          (fun j => tumourSlope q₁ α (ts j) β) θc := by
  unfold likelihood affineProd
  simp only [← tumourFactor_eq_affine]

/-- **Theorem 2 (concavity and unique maximizer).** Fix `θh ∈ [0, 1]` and a strand bias `β`, and
let `q₁ ∈ [0, 1]` and the purity `α ∈ (0, 1]`. Suppose

1. the healthy-sample likelihood `∏ᵢ P(Z^h_i | θh, β)` is positive;
2. the set `I = {θc ∈ [0, 1] | P(Z^t_j | θh, θc, β) > 0 for all j}` is nonempty;
3. some tumour read pair `j₀` has `π > 0`, `τ > 0` and `p s(β) ≠ a / 3`, so that its factor is not
   constant in `θc`.

Then `I` is an interval (convex), `θc ↦ log L(θh, θc, β | Z^h, Z^t)` is strictly concave on `I`,
the likelihood is log-concave on all of `[0, 1]` in the multiplicative form
`L(x) ^ (1 - t) L(y) ^ t ≤ L((1 - t) x + t y)` (`t ∈ [0, 1]`; this is the concavity of the
extended-valued `log L`, which is `-∞` off `I`), and `θc ↦ L(θh, θc, β | Z^h, Z^t)` has exactly one
maximizer `θ̂c` on `[0, 1]`; with `θh = 0` and `β = 1/2` this is the estimate of Eq. (6).

Source: Köster et al., Genome Biology 21 (2020), 98, "Estimating allele frequencies for somatic
tumor variants", Eqs. (6)–(7) and Theorem 2. -/
theorem likelihood_logConcave {q₁ α θh : ℝ} (hq₁ : q₁ ∈ Set.Icc 0 1) (hα : α ∈ Set.Ioc 0 1)
    (hθh : θh ∈ Set.Icc 0 1) (hs : Fin k → ReadPair) (ts : Fin l → ReadPair) (β : StrandBias)
    (hH : 0 < ∏ i, healthyFactor q₁ (hs i) θh β)
    (hI : (tumourPositivitySet q₁ α ts θh β).Nonempty) (j₀ : Fin l)
    (hπ : (ts j₀).mapProb ≠ 0) (hτ : (ts j₀).sampProb ≠ 0)
    (hpa : (ts j₀).varLik * strandLikelihood q₁ (ts j₀).strand β ≠ (ts j₀).refLik / 3) :
    Convex ℝ (tumourPositivitySet q₁ α ts θh β) ∧
      StrictConcaveOn ℝ (tumourPositivitySet q₁ α ts θh β)
        (fun θc => Real.log (likelihood q₁ α hs ts θh θc β)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        likelihood q₁ α hs ts θh x β ^ (1 - t) * likelihood q₁ α hs ts θh y β ^ t ≤
          likelihood q₁ α hs ts θh ((1 - t) * x + t * y) β) ∧
      ∃! θ, θ ∈ Set.Icc (0 : ℝ) 1 ∧
        IsMaxOn (fun θc => likelihood q₁ α hs ts θh θc β) (Set.Icc 0 1) θ := by
  set c := ∏ i, healthyFactor q₁ (hs i) θh β with hc
  set u := fun j => tumourFactor q₁ α (ts j) θh 0 β
  set v := fun j => tumourSlope q₁ α (ts j) β
  have hL : ∀ θc, likelihood q₁ α hs ts θh θc β = c * affineProd u v θc :=
    fun θc => likelihood_eq_mul_affineProd q₁ α hs ts θh θc β
  have hIeq := tumourPositivitySet_eq q₁ α ts θh β
  have hαIcc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ j, 0 ≤ u j + v j * x := fun x hx j => by
    simp only [u, v, ← tumourFactor_eq_affine]
    exact tumourFactor_nonneg hq₁ hαIcc hθh hx _ _
  have hv : v j₀ ≠ 0 := by
    simp only [v, tumourSlope]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hπ hτ) hα.1.ne') (sub_ne_zero.2 hpa)
  refine ⟨hIeq ▸ convex_positivitySet (convex_Icc 0 1) u v, ?_, ?_, ?_⟩
  · rw [hIeq]
    refine ((strictConcaveOn_log_affineProd (convex_Icc 0 1) u v j₀ hv).add_const
      (Real.log c)).congr fun x hx => ?_
    simp only [Pi.add_apply, hL]
    rw [Real.log_mul hH.ne' (affineProd_pos hx).ne', add_comm]
  · intro x hx y hy t ht
    have hFx : 0 ≤ affineProd u v x := Finset.prod_nonneg fun j _ => hnn x hx j
    have hFy : 0 ≤ affineProd u v y := Finset.prod_nonneg fun j _ => hnn y hy j
    rw [hL, hL, hL, Real.mul_rpow hH.le hFx, Real.mul_rpow hH.le hFy]
    have hcc : c ^ (1 - t) * c ^ t = c := by
      rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_one]
    calc c ^ (1 - t) * affineProd u v x ^ (1 - t) * (c ^ t * affineProd u v y ^ t)
        = (c ^ (1 - t) * c ^ t) * (affineProd u v x ^ (1 - t) * affineProd u v y ^ t) := by ring
      _ ≤ c * affineProd u v ((1 - t) * x + t * y) := by
        rw [hcc]
        exact mul_le_mul_of_nonneg_left
          (affineProd_rpow_mul_rpow_le (hnn x hx) (hnn y hy) ht.1 ht.2) hH.le
  · have hiff : ∀ θ, IsMaxOn (fun θc => likelihood q₁ α hs ts θh θc β) (Set.Icc 0 1) θ ↔
        IsMaxOn (affineProd u v) (Set.Icc 0 1) θ := fun θ => by
      simp only [isMaxOn_iff, hL]
      exact forall₂_congr fun z _ => mul_le_mul_iff_right₀ hH
    simp only [hiff]
    exact existsUnique_isMaxOn_affineProd hnn (hIeq ▸ hI) j₀ hv

/-! ### Posterior FDR control -/

/-- **Posterior FDR control for somatic calls.** Index `m` candidate calls by `Fin m`, and let `μ`
be the posterior law of the set `H0 ω` of calls that are not somatic tumour variants, with each
event `{i ∈ H0}` measurable. With `p i = μ {i ∉ H0}` the posterior probability that call `i` is a
somatic tumour variant:

1. for every call set `C`, the posterior expectation of the false discovery proportion
   `|C ∩ H0| / max |C| 1` is `FDR(C) = (1 / |C|) ∑_{i ∈ C} (1 - p i)` (`0` for `C = ∅`);
2. if the calls are sorted by `1 - p i` in ascending order (`p` antitone) and `γ ≥ 0`, the longest
   prefix whose running mean of `1 - p i` stays at most `γ` (`bayesFDRCount p γ` calls) has
   `FDR ≤ γ`, every set with `FDR ≤ γ` is no larger, every shorter prefix also has `FDR ≤ γ`, and
   every longer prefix (up to `m`) has `FDR > γ`.

Source: Köster et al., Genome Biology 21 (2020), 98, "False discovery rate control". -/
theorem posterior_fdr_control {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (H0 : Ω → Finset (Fin m)) (hH0 : ∀ i, MeasurableSet {ω | i ∈ H0 ω})
    (hp : Antitone fun i => μ.real {ω | i ∉ H0 ω}) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ C : Finset (Fin m), ∫ ω, falseDiscoveryProportion (H0 ω) C ∂μ =
        posteriorExpectedFDR (fun i => μ.real {ω | i ∉ H0 ω}) C) ∧
      (let p := fun i => μ.real {ω | i ∉ H0 ω}
       posteriorExpectedFDR p (firstCalls m (bayesFDRCount p γ)) ≤ γ ∧
        (∀ C : Finset (Fin m), posteriorExpectedFDR p C ≤ γ → C.card ≤ bayesFDRCount p γ) ∧
        (∀ j ≤ bayesFDRCount p γ, posteriorExpectedFDR p (firstCalls m j) ≤ γ) ∧
        (∀ j, bayesFDRCount p γ < j → j ≤ m → γ < posteriorExpectedFDR p (firstCalls m j))) :=
  ⟨fun C => integral_falseDiscoveryProportion H0 hH0 C, bayesFDRCount_spec hp hγ⟩

/-! ### The combined statement -/

/-- **Linear-time likelihood and posterior FDR control for somatic variant calls.** For `k` healthy
and `l` tumour read pairs (`ReadPair`), strand-overlap probability `q₁`, purity `α` and strand bias
`β`:

1. (Theorem 3, Eq. 1) for all `θh, θc`, the likelihood `L(θh, θc, β | Z^h, Z^t)` equals the sum
   over all `4 ^ (k + l)` latent configurations of the joint likelihood of the read pairs and their
   latent indicators, and is the product of the three-term read factors;
2. (Theorem 1, Corollary 1) for all `θh, θc`, `likelihoodTerm` evaluates `L` with exactly
   `14 k + 22 l + 1` arithmetic operations;
3. (Theorem 2) under the hypotheses of `likelihood_logConcave` (`q₁ ∈ [0, 1]`, `α ∈ (0, 1]`,
   `θh ∈ [0, 1]`, positive healthy-sample likelihood, nonempty `I`, and a tumour read pair with
   `π > 0`, `τ > 0`, `p s(β) ≠ a / 3`), `log L` is strictly concave in `θc` on the interval `I`,
   `L` is log-concave on `[0, 1]`, and `L` has a unique maximizer `θ̂c ∈ [0, 1]`;
4. (FDR control) for every probability measure `μ` (the posterior law) on a measurable space `Ω`
   and every `H0 : Ω → Finset (Fin m)` (the set of calls among `m` calls that are not somatic
   tumour variants) such that each event `{i ∈ H0}` is measurable, with `p i = μ {i ∉ H0}`: the
   posterior expectation of the false discovery proportion of every call set `C` is
   `FDR(C) = (1 / |C|) ∑_{i ∈ C} (1 - p i)`, with `FDR(∅) = 0`; and if moreover the calls are
   sorted by `p` decreasing and `γ ≥ 0`, the longest prefix whose running mean of `1 - p i` is at
   most `γ` has `FDR ≤ γ`, and every call set with `FDR ≤ γ` has at most as many calls.

Source: Köster et al., Genome Biology 21 (2020), 98, "Foundation of the approach" (Eq. 1,
Theorem 1, Theorem 2, "False discovery rate control") and Methods ("Statements", Theorem 3,
Eqs. 37–39, Corollary 1). -/
theorem linear_time_likelihood_and_posterior_fdr_control {q₁ α θh : ℝ}
    (hs : Fin k → ReadPair) (ts : Fin l → ReadPair) (β : StrandBias) :
    (∀ θh' θc, likelihood q₁ α hs ts θh' θc β = latentSumLikelihood q₁ α hs ts θh' θc β ∧
        Fintype.card (LatentConfig k l) = 4 ^ (k + l)) ∧
      (∀ θh' θc, (likelihoodTerm q₁ α hs ts θh' θc β).eval = likelihood q₁ α hs ts θh' θc β ∧
        (likelihoodTerm q₁ α hs ts θh' θc β).ops = 14 * k + 22 * l + 1) ∧
      (q₁ ∈ Set.Icc 0 1 → α ∈ Set.Ioc 0 1 → θh ∈ Set.Icc 0 1 →
        0 < ∏ i, healthyFactor q₁ (hs i) θh β → (tumourPositivitySet q₁ α ts θh β).Nonempty →
        ∀ j₀ : Fin l, (ts j₀).mapProb ≠ 0 → (ts j₀).sampProb ≠ 0 →
          (ts j₀).varLik * strandLikelihood q₁ (ts j₀).strand β ≠ (ts j₀).refLik / 3 →
          StrictConcaveOn ℝ (tumourPositivitySet q₁ α ts θh β)
              (fun θc => Real.log (likelihood q₁ α hs ts θh θc β)) ∧
            (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              likelihood q₁ α hs ts θh x β ^ (1 - t) * likelihood q₁ α hs ts θh y β ^ t ≤
                likelihood q₁ α hs ts θh ((1 - t) * x + t * y) β) ∧
            ∃! θ, θ ∈ Set.Icc (0 : ℝ) 1 ∧
              IsMaxOn (fun θc => likelihood q₁ α hs ts θh θc β) (Set.Icc 0 1) θ) ∧
      (∀ {m : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (H0 : Ω → Finset (Fin m)),
        (∀ i, MeasurableSet {ω | i ∈ H0 ω}) →
        (∀ C : Finset (Fin m), ∫ ω, falseDiscoveryProportion (H0 ω) C ∂μ =
          posteriorExpectedFDR (fun i => μ.real {ω | i ∉ H0 ω}) C) ∧
        (Antitone (fun i => μ.real {ω | i ∉ H0 ω}) → ∀ γ : ℝ, 0 ≤ γ →
          let p := fun i => μ.real {ω | i ∉ H0 ω}
          posteriorExpectedFDR p (firstCalls m (bayesFDRCount p γ)) ≤ γ ∧
            ∀ C : Finset (Fin m), posteriorExpectedFDR p C ≤ γ → C.card ≤ bayesFDRCount p γ)) := by
  refine ⟨fun θh' θc => ⟨likelihood_eq_sum_latent q₁ α hs ts θh' θc β, card_latentConfig k l⟩,
    fun θh' θc => ⟨eval_likelihoodTerm q₁ α hs ts θh' θc β, ops_likelihoodTerm q₁ α hs ts θh' θc β⟩,
    fun hq₁ hα hθh hH hI j₀ hπ hτ hpa => ?_, fun μ _ H0 hH0 => ?_⟩
  · exact (likelihood_logConcave hq₁ hα hθh hs ts β hH hI j₀ hπ hτ hpa).2
  · refine ⟨fun C => integral_falseDiscoveryProportion H0 hH0 C, fun hp γ hγ => ?_⟩
    obtain ⟨h1, h2, -⟩ := bayesFDRCount_spec hp hγ
    exact ⟨h1, h2⟩

end Domains.Biology.CancerGenomics.SomaticVariantLikelihood

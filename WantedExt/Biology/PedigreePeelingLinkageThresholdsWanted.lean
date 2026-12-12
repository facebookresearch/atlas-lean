/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.Kinship
public import MathlibExt.Probability.OrnsteinUhlenbeck
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Pedigree peeling and genome-wide linkage thresholds

Formal target statements for two theorems of statistical genetics:

1. **Elston–Stewart exact pedigree likelihood peeling (1971), with the Cannings–Thompson–Skolnick
   generalization (1978):** the likelihood
   $L = \sum_{g} \prod_{i \in F} P(g_i) \prod_{i \notin F} P(g_i \mid g_{f(i)}, g_{m(i)})
   \prod_i P(y_i \mid g_i)$ of a pedigree of $n$ individuals with $G$ genotypes each, a sum of
   $G^n$ terms, is computed exactly with $O(n G^3)$ additions and multiplications when the pedigree
   has no loops, and with $O(n G^{k+1})$ when the individuals are peeled in an order whose cutsets
   have at most $k$ members.
2. **Lander–Kruglyak genome-wide linkage threshold (1995):** for a linkage score that is a
   stationary Ornstein–Uhlenbeck process with correlation $e^{-2\rho\Delta}$ on each of $C$
   independent chromosomes of total genetic length $G$, the probability that the score reaches
   $T$ somewhere in the genome is asymptotic to $(C + 2\rho G T^2)\,\bar\Phi(T)$ as $T \to \infty$.

Arithmetic cost is measured by straight-line programs (`SLPInstr`, `slpOutput`): sequences of
instructions, each reading one input parameter, writing a real constant, or adding or multiplying
two earlier results. A program computes the likelihood when its output equals `pedigreeLikelihood`
for every real assignment of the parameters, so the program depends only on the pedigree, the
genotype set and the peeling order, never on the parameter values.

The Ornstein–Uhlenbeck model of the score is a hypothesis of the second statement, as in Lander
and Kruglyak: it is the dense-map limit of the null multipoint score process, which is not
formalized here.

Sources:
- R. C. Elston and J. Stewart, *A general model for the genetic analysis of pedigree data*,
  Human Heredity 21 (1971), 523–542.
- C. Cannings, E. A. Thompson and M. H. Skolnick, *Probability functions on complex pedigrees*,
  Advances in Applied Probability 10 (1978), 26–61.
- E. S. Lander and L. Kruglyak, *Genetic dissection of complex traits: guidelines for interpreting
  and reporting linkage results*, Nature Genetics 11 (1995), 241–247.
- E. S. Lander and D. Botstein, *Mapping Mendelian factors underlying quantitative traits using
  RFLP linkage maps*, Genetics 121 (1989), 185–199.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.Kinship
open scoped NNReal

namespace WantedExt.Biology.PedigreePeelingLinkageThresholdsWanted

/-! ## Elston–Stewart exact pedigree likelihood peeling -/

/-- The parameters of the likelihood of a pedigree on the individuals `Fin n` with genotype set
`γ`: `founderPrior i g`, the prior probability `P(g_i = g)` of founder `i`;
`transmission f m c`, the probability that a child of a father of genotype `f` and a mother of
genotype `m` has genotype `c`; and `penetrance i g`, the probability `P(y_i ∣ g_i = g)` of the
observed phenotype `y_i` of individual `i` given genotype `g` (Elston and Stewart 1971). -/
inductive PedigreeParam (n : ℕ) (γ : Type*) where
  /-- The founder prior `P(g_i = g)`. -/
  | founderPrior (i : Fin n) (g : γ)
  /-- The transmission probability `P(child = c ∣ father = f, mother = m)`. -/
  | transmission (f m c : γ)
  /-- The penetrance `P(y_i ∣ g_i = g)`. -/
  | penetrance (i : Fin n) (g : γ)

/-- The factor of individual `i` in the likelihood term of the joint genotype assignment `g`:
the founder prior `P(g i)` if `i` is a founder, otherwise the transmission probability
`P(g i ∣ g (f i), g (m i))` from its father `f i` and mother `m i`, times the penetrance
`P(y_i ∣ g i)`. -/
noncomputable def likelihoodFactor {n : ℕ} {γ : Type*} (P : Pedigree n)
    (x : PedigreeParam n γ → ℝ) (g : Fin n → γ) (i : Fin n) : ℝ :=
  (match P.parents i with
    | none => x (.founderPrior i (g i))
    | some p => x (.transmission (g (p 0)) (g (p 1)) (g i))) * x (.penetrance i (g i))

/-- The pedigree likelihood
`L = ∑_g ∏_{i founder} P(g i) ∏_{i not founder} P(g i ∣ g (f i), g (m i)) ∏_i P(y_i ∣ g i)`,
summed over all `G ^ n` joint genotype assignments `g : Fin n → γ` (Elston and Stewart 1971). -/
noncomputable def pedigreeLikelihood {n : ℕ} {γ : Type*} [Fintype γ] (P : Pedigree n)
    (x : PedigreeParam n γ → ℝ) : ℝ :=
  ∑ g : Fin n → γ, ∏ i, likelihoodFactor P x g i

/-- An instruction of a straight-line program over the input variables `V`: read the input `v`,
write the real constant `c`, or add or multiply the results of the instructions at positions `j`
and `k` (counted from `0`). -/
inductive SLPInstr (V : Type*) where
  /-- Read the input variable `v`. -/
  | input (v : V)
  /-- Write the real constant `c`. -/
  | const (c : ℝ)
  /-- Add the results at positions `j` and `k`. -/
  | add (j k : ℕ)
  /-- Multiply the results at positions `j` and `k`. -/
  | mul (j k : ℕ)

/-- The result of one instruction, given the input values `x` and the results `vals` of the
instructions before it. A position that is not earlier than the instruction reads as `0`. -/
noncomputable def SLPInstr.value {V : Type*} (x : V → ℝ) (vals : List ℝ) : SLPInstr V → ℝ
  | .input v => x v
  | .const c => c
  | .add j k => vals.getD j 0 + vals.getD k 0
  | .mul j k => vals.getD j 0 * vals.getD k 0

/-- The output of a straight-line program on the input values `x`: the result of its last
instruction (`0` for the empty program). Its arithmetic cost is its length. -/
noncomputable def slpOutput {V : Type*} (prog : List (SLPInstr V)) (x : V → ℝ) : ℝ :=
  (prog.foldl (fun vals ins => vals ++ [ins.value x vals]) []).getLastD 0

/-- The marriage graph of a pedigree (Cannings, Thompson and Skolnick 1978): a bipartite graph
on the individuals `Sum.inl i` and the parent pairs `Sum.inr (f, m)` (father `f`, mother `m`),
joining each pair that has a child to the father, the mother and each child of the pair. The
pedigree has no marriage or inbreeding loops exactly when this graph is acyclic. -/
def marriageGraph {n : ℕ} (P : Pedigree n) : SimpleGraph (Fin n ⊕ Fin n × Fin n) :=
  SimpleGraph.fromRel fun a b => ∃ i f m, a = .inl i ∧ b = .inr (f, m) ∧
    (∃ c, P.parents c = some ![f, m]) ∧ (i = f ∨ i = m ∨ P.parents i = some ![f, m])

/-- The moral graph of a pedigree: two distinct individuals are adjacent when both belong to the
trio `{c, f c, m c}` of some non-founder `c` and its parents, i.e. when some transmission factor
of the likelihood depends on both of their genotypes. -/
def moralGraph {n : ℕ} (P : Pedigree n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => ∃ c p, P.parents c = some p ∧
    (i = c ∨ i = p 0 ∨ i = p 1) ∧ (j = c ∨ j = p 0 ∨ j = p 1)

/-- The cutset of `v` when the genotypes of the individuals are summed out (peeled) in the order
`rank` (`v` is peeled at step `rank v`): the individuals `u` peeled after `v` that are joined to
`v` by a walk in the moral graph all of whose other vertices are peeled before `v`. The function
produced by peeling `v` depends exactly on the genotypes of its cutset (Cannings, Thompson and
Skolnick 1978); these are the later neighbours of `v` in the elimination graph of `rank`. -/
def peelingCutset {n : ℕ} (P : Pedigree n) (rank : Fin n ≃ Fin n) (v : Fin n) : Set (Fin n) :=
  {u | rank v < rank u ∧ ∃ w : (moralGraph P).Walk v u,
    ∀ y ∈ w.support, y = v ∨ y = u ∨ rank y < rank v}

/-- **Elston–Stewart exact pedigree likelihood peeling** (Elston and Stewart 1971, Human
Heredity 21, 523–542; Cannings, Thompson and Skolnick 1978, Adv. Appl. Probab. 10, 26–61).
There is a constant `C` such that for every pedigree `P` on `n` individuals and every finite
nonempty genotype set `γ` with `G = Fintype.card γ` elements:

1. (Loop-free pedigrees, Elston–Stewart) If the marriage graph of `P` is acyclic, some
   straight-line program of length at most `C * (n + 1) * G ^ 3` computes the likelihood:
   its output equals `pedigreeLikelihood P x` for every real parameter assignment `x`.
2. (General pedigrees, Cannings–Thompson–Skolnick) For every peeling order `rank` and every `k`
   bounding the size of every cutset `peelingCutset P rank v`, some straight-line program of
   length at most `C * (n + 1) * G ^ (k + 1)` computes the likelihood.

The likelihood is a sum of `G ^ n` products, so both bounds are exponentially smaller than the
direct sum for fixed `G` and `k`. -/
theorem_wanted elston_stewart_peeling :
    ∃ C : ℕ, ∀ (n : ℕ) (P : Pedigree n) (γ : Type) [Fintype γ] [Nonempty γ],
      ((marriageGraph P).IsAcyclic →
        ∃ prog : List (SLPInstr (PedigreeParam n γ)),
          prog.length ≤ C * (n + 1) * Fintype.card γ ^ 3 ∧
          ∀ x, slpOutput prog x = pedigreeLikelihood P x) ∧
      ∀ (rank : Fin n ≃ Fin n) (k : ℕ), (∀ v, (peelingCutset P rank v).ncard ≤ k) →
        ∃ prog : List (SLPInstr (PedigreeParam n γ)),
          prog.length ≤ C * (n + 1) * Fintype.card γ ^ (k + 1) ∧
          ∀ x, slpOutput prog x = pedigreeLikelihood P x

/-! ## Lander–Kruglyak genome-wide linkage significance threshold -/

/-- The upper tail `Φ̄(T) = P(Z > T)` of the standard normal law. -/
noncomputable def normalTail (T : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Ioi T)

/-- Lander and Kruglyak's genome-wide exceedance approximation `(C + 2 ρ G T²) Φ̄(T)` for `C`
chromosomes of total genetic length `G` (in Morgans), crossover rate parameter `ρ` and one-sided
threshold `T` on the `Z`-score scale (Lander and Kruglyak 1995). -/
noncomputable def genomeWideExceedance (C ρ G T : ℝ) : ℝ :=
  (C + 2 * ρ * G * T ^ 2) * normalTail T

/-- **Lander–Kruglyak genome-wide linkage threshold theorem** (Lander and Kruglyak 1995, Nature
Genetics 11, 241–247). Let `C ≥ 1` chromosomes have genetic lengths `L c > 0` (in Morgans), with
total length `G = ∑ c, L c`, and let `ρ` be the crossover rate parameter (`ρ = 1` for a
backcross, `ρ = 2` for affected sib pairs; `ρ > 0` follows from the positive rate `2 ρ` of the
Ornstein–Uhlenbeck hypothesis). Suppose that under the probability measure `P` the
linkage score `Z c t` at map position `t` of chromosome `c` is, for each `c`, a stationary
Ornstein–Uhlenbeck process with rate `2 ρ` and noise amplitude `2 √ρ`, i.e. a centered Gaussian
process with unit variance and `Cov(Z c s, Z c t) = e^{-2 ρ |t - s|}`, that it has continuous
paths, and that the score processes of different chromosomes are independent. Then the
probability that the score reaches `T` at some position `t ∈ [0, L c]` of some chromosome `c`
is asymptotic to `genomeWideExceedance C ρ G T = (C + 2 ρ G T²) Φ̄(T)`: their ratio tends to `1`
as `T → ∞`. -/
theorem_wanted lander_kruglyak_genome_wide_threshold
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {C : ℕ} (hC : 0 < C) (L : Fin C → ℝ) (hL : ∀ c, 0 < L c) (ρ : ℝ)
    (Z : Fin C → ℝ≥0 → Ω → ℝ)
    (hOU : ∀ c, IsStationaryOrnsteinUhlenbeck (2 * ρ) (2 * Real.sqrt ρ) (Z c) P)
    (hcont : ∀ c ω, Continuous fun t => Z c t ω)
    (hindep : iIndepFun (fun c ω => fun t => Z c t ω) P) :
    Tendsto (fun T : ℝ =>
        P.real {ω | ∃ c, ∃ t : ℝ≥0, (t : ℝ) ≤ L c ∧ T ≤ Z c t ω} /
          genomeWideExceedance C ρ (∑ c, L c) T)
      atTop (𝓝 1)

end WantedExt.Biology.PedigreePeelingLinkageThresholdsWanted

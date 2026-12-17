/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.Kinship
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Pedigree likelihood peeling

The likelihood of a pedigree whose founder priors, transmission probabilities and penetrances
are real parameters; straight-line programs over those parameters, which add and multiply
earlier results, as a model of arithmetic cost; and the marriage graph, the moral graph and the
peeling cutsets of a pedigree.

## Main definitions

* `PedigreeParam`, `likelihoodFactor`, `pedigreeLikelihood`: the pedigree likelihood.
* `SLPInstr`, `SLPInstr.value`, `slpOutput`: straight-line programs and their output.
* `marriageGraph`, `moralGraph`, `peelingCutset`: the graphs and cutsets of a pedigree.

## References

* R. C. Elston and J. Stewart, *A general model for the genetic analysis of pedigree data*,
  Human Heredity 21 (1971), 523–542 (not read; unverified).
* C. Cannings, E. A. Thompson and M. H. Skolnick, *Probability functions on complex pedigrees*,
  Advances in Applied Probability 10 (1978), 26–61 (not read; unverified).
* E. Kaltofen, *Greatest common divisors of polynomials given by straight-line programs*,
  Journal of the ACM 35 (1988), 231–264.
* S. L. Lauritzen and N. A. Sheehan, *Graphical models for genetic analyses*, Statistical
  Science 18 (2003), 489–514.
-/

@[expose] public section

open MathlibExt.Biology.StatisticalGenetics.Kinship

namespace Domains.Biology.StatisticalGenetics.PedigreePeeling

/-- **Parameters of the pedigree likelihood.** For $n$ individuals $0, \dots, n-1$ and a set
$\Gamma$ of genotypes, the parameter labels are: a founder prior $\pi_i(c)$ for each individual
$i$ and genotype $c$, the label of the prior probability that $i$, as a founder, has genotype
$c$; a transmission probability $\tau(a, b, c)$ for each triple of genotypes, the label of the
probability that a child of a father of genotype $a$ and a mother of genotype $b$ has genotype
$c$; and a penetrance $\varphi_i(c)$ for each individual $i$ and genotype $c$, the label of the
probability of the observed phenotype of $i$ given genotype $c$.

Source: founder genotype probabilities and transmission probabilities follow S. L. Lauritzen and
N. A. Sheehan, *Graphical models for genetic analyses*, Statistical Science 18 (2003), 489–514,
Section 2.4.3, equation (7), p. 496, and penetrances, the distribution of the phenotype of an
individual given its genotype, their Section 2.4.4, p. 496. They credit peeling, the
computation of such pedigree likelihoods, to R. C. Elston and J. Stewart (1971) (not read;
unverified), among others, in Section 3, p. 496. The encoding of the parameters as labels is
derived here. -/
inductive PedigreeParam (n : ℕ) (γ : Type*) where
  /-- **Founder prior.** The label $\pi_i(c)$ of the prior probability that individual $i$, as a
  founder, has genotype $c$.

  Source: founder genotype probabilities follow S. L. Lauritzen and N. A. Sheehan, *Graphical
  models for genetic analyses*, Statistical Science 18 (2003), 489–514, Section 2.4.3,
  equation (7), p. 496. -/
  | founderPrior (i : Fin n) (g : γ)
  /-- **Transmission probability.** The label $\tau(a, b, c)$ of the probability that a child of
  a father of genotype $a$ and a mother of genotype $b$ has genotype $c$.

  Source: transmission probabilities follow S. L. Lauritzen and N. A. Sheehan, *Graphical models
  for genetic analyses*, Statistical Science 18 (2003), 489–514, Section 2.4.3, equation (7),
  p. 496. -/
  | transmission (f m c : γ)
  /-- **Penetrance.** The label $\varphi_i(c)$ of the probability of the observed phenotype of
  individual $i$ given genotype $c$.

  Source: penetrances follow S. L. Lauritzen and N. A. Sheehan, *Graphical models for genetic
  analyses*, Statistical Science 18 (2003), 489–514, Section 2.4.4, p. 496, where the penetrance
  is the distribution of the phenotype of an individual given its genotype. -/
  | penetrance (i : Fin n) (g : γ)

/-- **Likelihood factor of one individual.** Take a pedigree on the individuals $0, \dots, n-1$,
an assignment of a real value to each parameter label (the values written $\pi_i(c)$,
$\tau(a, b, c)$ and $\varphi_i(c)$ like the labels), a joint genotype assignment $g$ giving each
individual $j$ a genotype $g_j$, and an individual $i$. The factor of $i$ is
$\pi_i(g_i)\,\varphi_i(g_i)$ if $i$ is a founder, and $\tau(g_f, g_m, g_i)\,\varphi_i(g_i)$ if
$i$ has father $f$ and mother $m$.

Source: the factors follow S. L. Lauritzen and N. A. Sheehan, *Graphical models for genetic
analyses*, Statistical Science 18 (2003), 489–514: a founder genotype probability for each
founder and a transmission probability for each other individual, Section 2.4.3, equation (7),
p. 496, and a penetrance, Section 2.4.4, p. 496. Giving every individual a penetrance factor is
derived here. -/
noncomputable def likelihoodFactor {n : ℕ} {γ : Type*} (P : Pedigree n)
    (x : PedigreeParam n γ → ℝ) (g : Fin n → γ) (i : Fin n) : ℝ :=
  (match P.parents i with
    | none => x (.founderPrior i (g i))
    | some p => x (.transmission (g (p 0)) (g (p 1)) (g i))) * x (.penetrance i (g i))

/-- **Pedigree likelihood.** For a pedigree on the individuals $0, \dots, n-1$, a finite set
$\Gamma$ of genotypes and an assignment of a real value to each parameter label, the likelihood
is $L = \sum_{g} \prod_{i=0}^{n-1} F_i(g)$, where the sum runs over all $\lvert\Gamma\rvert^n$
maps $g$ from the individuals to $\Gamma$ and $F_i(g)$ is the likelihood factor of individual
$i$ under $g$: $\pi_i(g_i)\,\varphi_i(g_i)$ for a founder, $\tau(g_f, g_m, g_i)\,\varphi_i(g_i)$
for an individual with father $f$ and mother $m$.

Source: with probabilities as the parameter values, the product of the factors is the joint
probability of the genotypes and the phenotypes in the genotype network of S. L. Lauritzen and
N. A. Sheehan, *Graphical models for genetic analyses*, Statistical Science 18 (2003), 489–514,
Section 2.4.3, equation (7), p. 496, extended by the phenotype nodes of their Section 2.4.4,
p. 496, and the sum over all genotype assignments is the likelihood of the phenotypes. They
credit peeling, the computation of such likelihoods, to R. C. Elston and J. Stewart (1971) (not
read; unverified) and to C. Cannings, E. A. Thompson and M. H. Skolnick (1978) (not read;
unverified), among others, in Section 3, p. 496. -/
noncomputable def pedigreeLikelihood {n : ℕ} {γ : Type*} [Fintype γ] (P : Pedigree n)
    (x : PedigreeParam n γ → ℝ) : ℝ :=
  ∑ g : Fin n → γ, ∏ i, likelihoodFactor P x g i

/-- **Instruction of a straight-line program.** An instruction over a set $V$ of input variables
does one of four things: read an input variable $v \in V$; write a real constant $c$; add the
results of the instructions at two positions $j$ and $k$ of the program; or multiply them.
Positions are counted from $0$.

Source: straight-line programs follow E. Kaltofen, *Greatest common divisors of polynomials
given by straight-line programs*, Journal of the ACM 35 (1988), 231–264, Section 2, Definition,
where each step applies $+$, $-$, $\times$ or $\div$ to two operands, each an input, a scalar or
the result of an earlier step; keeping only addition and multiplication, giving inputs and
constants instructions of their own and naming earlier results by their positions is derived
here. -/
inductive SLPInstr (V : Type*) where
  /-- **Input instruction.** Read the input variable $v$.

  Source: the inputs of a straight-line program follow E. Kaltofen, *Greatest common divisors of
  polynomials given by straight-line programs*, Journal of the ACM 35 (1988), 231–264, Section 2,
  Definition, axiom (SLP1); reading an input by an instruction of its own is derived here. -/
  | input (v : V)
  /-- **Constant instruction.** Write the real constant $c$.

  Source: the scalars of a straight-line program follow E. Kaltofen, *Greatest common divisors
  of polynomials given by straight-line programs*, Journal of the ACM 35 (1988), 231–264,
  Section 2, Definition, axiom (SLP1); writing a constant by an instruction of its own is derived
  here. -/
  | const (c : ℝ)
  /-- **Addition instruction.** Add the results at positions $j$ and $k$.

  Source: addition steps follow E. Kaltofen, *Greatest common divisors of polynomials given by
  straight-line programs*, Journal of the ACM 35 (1988), 231–264, Section 2, Definition, axioms
  (SLP2) and (SLP3); naming the two operands by their positions is derived here. -/
  | add (j k : ℕ)
  /-- **Multiplication instruction.** Multiply the results at positions $j$ and $k$.

  Source: multiplication steps follow E. Kaltofen, *Greatest common divisors of polynomials
  given by straight-line programs*, Journal of the ACM 35 (1988), 231–264, Section 2,
  Definition, axioms (SLP2) and (SLP3); naming the two operands by their positions is derived
  here. -/
  | mul (j k : ℕ)

/-- **Result of one instruction.** Given real values of the input variables and the list of the
results of the instructions before it, an instruction's result is the value of the input
variable it reads, the constant it writes, or the sum or the product of the results at its two
positions. A position that is not among the earlier instructions reads as $0$.

Source: the results follow the semantics in E. Kaltofen, *Greatest common divisors of
polynomials given by straight-line programs*, Journal of the ACM 35 (1988), 231–264, Section 2,
Definition, axiom (SLP3); the reading of a position that is not among the earlier instructions
as $0$ is this formalization's convention. -/
noncomputable def SLPInstr.value {V : Type*} (x : V → ℝ) (vals : List ℝ) : SLPInstr V → ℝ
  | .input v => x v
  | .const c => c
  | .add j k => vals.getD j 0 + vals.getD k 0
  | .mul j k => vals.getD j 0 * vals.getD k 0

/-- **Output of a straight-line program.** On given real values of its input variables, the
instructions of a program are evaluated in order, each from the results of those before it.
The output is the result of the last instruction, or $0$ for the empty program.

Source: evaluating the steps in order, each from inputs, scalars and earlier results, follows
E. Kaltofen, *Greatest common divisors of polynomials given by straight-line programs*, Journal
of the ACM 35 (1988), 231–264, Section 2, Definition, axiom (SLP3), where the program computes
the result of every step; taking the result of the last instruction as the output, and $0$ for
the empty program, is this formalization's convention. -/
noncomputable def slpOutput {V : Type*} (prog : List (SLPInstr V)) (x : V → ℝ) : ℝ :=
  (prog.foldl (fun vals ins => vals ++ [ins.value x vals]) []).getLastD 0

/-- **Marriage graph of a pedigree.** For a pedigree on the individuals $0, \dots, n-1$, the
marriage graph is the simple graph whose vertices are the individuals and the ordered pairs
$(f, m)$ of individuals. An individual $i$ and a pair $(f, m)$ are adjacent exactly when some
individual has father $f$ and mother $m$, and $i$ is $f$, is $m$, or has father $f$ and mother
$m$. No two individuals and no two pairs are adjacent.

Source: the marriage graph follows S. L. Lauritzen and N. A. Sheehan, *Graphical models for
genetic analyses*, Statistical Science 18 (2003), 489–514, Section 2.1, p. 490, where the nodes
are the individuals and the marriages, each individual is joined to the marriages it takes part
in and each marriage to its offspring, and the directions are by convention left out; they
credit these two kinds of node and of arc to C. Cannings, E. A. Thompson and M. H. Skolnick
(1978) (not read; unverified), among others. This encoding of its vertices, with a marriage as
the ordered pair of the parents of a child, is derived here. -/
def marriageGraph {n : ℕ} (P : Pedigree n) : SimpleGraph (Fin n ⊕ Fin n × Fin n) :=
  SimpleGraph.fromRel fun a b => ∃ i f m, a = .inl i ∧ b = .inr (f, m) ∧
    (∃ c, P.parents c = some ![f, m]) ∧ (i = f ∨ i = m ∨ P.parents i = some ![f, m])

/-- **Moral graph of a pedigree.** For a pedigree on the individuals $0, \dots, n-1$, the moral
graph is the simple graph on the individuals in which two distinct individuals $i \ne j$ are
adjacent exactly when some individual $c$ with father $f$ and mother $m$ has both $i$ and $j$ in
$\{c, f, m\}$.

Source: the moral graph, formed from a directed graph by removing the directions of its edges
and joining every two parents of a common child, follows S. L. Lauritzen and N. A. Sheehan,
*Graphical models for genetic analyses*, Statistical Science 18 (2003), 489–514, Section 3.1.1,
pp. 496–497; the directed graph moralized here is their relationship graph of a pedigree, with
an arc from each parent to each child (Section 2.1, p. 490). -/
def moralGraph {n : ℕ} (P : Pedigree n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => ∃ c p, P.parents c = some p ∧
    (i = c ∨ i = p 0 ∨ i = p 1) ∧ (j = c ∨ j = p 0 ∨ j = p 1)

/-- **Peeling cutset.** For a pedigree on the individuals $0, \dots, n-1$, a peeling order, that
is a permutation $r$ of $\{0, \dots, n-1\}$ under which individual $v$ is peeled at step $r(v)$,
and an individual $v$: the peeling cutset of $v$ is the set of individuals $u$ with
$r(v) < r(u)$ for which some walk from $v$ to $u$ in the moral graph has each of its vertices
equal to $v$, equal to $u$, or equal to an individual $y$ with $r(y) < r(v)$.

Source: cutsets of a peeling order follow S. L. Lauritzen and N. A. Sheehan, *Graphical models
for genetic analyses*, Statistical Science 18 (2003), 489–514, Section 3.1.1, p. 498, where a
peeling sequence is an elimination ordering of the moral graph, eliminating a node joins every
two of its neighbors that are not yet joined, and these fill-in edges make the cutsets of
C. Cannings, E. A. Thompson and M. H. Skolnick (1978) (not read; unverified) complete sets. This
definition through walks in the moral graph is derived here. -/
def peelingCutset {n : ℕ} (P : Pedigree n) (rank : Fin n ≃ Fin n) (v : Fin n) : Set (Fin n) :=
  {u | rank v < rank u ∧ ∃ w : (moralGraph P).Walk v u,
    ∀ y ∈ w.support, y = v ∨ y = u ∨ rank y < rank v}

end Domains.Biology.StatisticalGenetics.PedigreePeeling

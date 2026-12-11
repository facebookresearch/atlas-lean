/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Complexity.NPComplete.IntegerProgrammingDefs
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Logics.Propositional.CNF.Restriction
public import WantedExt.Complexity.KeyTheorems.ParameterizedWanted

/-!
# Instance compression of parametric problems

A parametric problem is a set of instances $\langle x, 1^n \rangle$ of a bitstring $x$ and a
parameter $n$ written in unary. It is compressible within a set $A$ of bitstrings when a
polynomial-time map sends every instance to a bitstring of length at most $p(n)$, for a
polynomial $p$, that lies in $A$ exactly when the instance belongs to the problem. This module
defines compressibility, its probabilistic and advice variants and W-reductions, and the
parametric versions of SAT, VC, Clique, OR-SAT, Dominating Set and Integer Programming whose
parameter is the witness size. It states as wanted theorems that W-reductions transfer
compressibility, that OR-SAT W-reduces to Clique, Clique to SAT, and SAT to Dominating Set and
to Integer Programming, and that VC is self-compressible.

Conventions:

* A parametric problem is a `ParamProblem` `L`, and $\langle x, 1^n \rangle$ belongs to it when
  `L x n = true`. Polynomial-time maps receive $\langle x, 1^n \rangle$ as the pair
  `(x, List.replicate n true)` and run on its canonical bitstring encoding, as in `FPTTime`;
  `paramLang L` is the set of these encodings of the instances in `L`.
* A probabilistic map reads a uniformly random bitstring of length $q(|x| + n)$, for a
  polynomial $q$, and probabilities are counts of such strings, as in
  `Cslib.Complexity.Classes.BPP`.
* Formulas are CNF formulas written as in the SAT language of the Cook–Levin theorem
  (`Cslib.CookLevin.encodeCNF`), and VC and Clique instances are written as in the CLIQUE and
  VERTEX-COVER languages (`Cslib.Complexity.Karp.encodeKG`). Dominating Set and Integer
  Programming take the instances, and the well-formedness conditions, of the decision problems
  `MetaMathlibExt.Complexity.NPComplete.DominatingSet.dominatingSetDec` and
  `MetaMathlibExt.Complexity.NPComplete.IntegerProgramming.integerProgrammingDec`.
* $\lceil \log_2 m \rceil$ is `Nat.clog 2 m`, the least $e$ with $m \le 2^e$, which is $0$ for
  $m \le 1$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.InstanceCompression

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.KeyTheorems.Parameterized (ParamProblem)
open MetaMathlibExt.Complexity.NPComplete
open Cslib.Logic.LegacyPL
open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.Karp (kgDec)

/-- **The language of a parametric problem.** For a parametric problem $L$, its language is the
set of bitstrings $\langle x, 1^n \rangle$ with $L(x, n) = \mathrm{true}$, for $x$ a bitstring and
$n \in \mathbb{N}$, where $\langle x, 1^n \rangle$ is the canonical bitstring encoding of the
pair of $x$ and the bitstring $1^n$ of $n$ entries all true.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def paramLang (L : ParamProblem) : Set (List Bool) :=
  {w | ∃ (x : List Bool) (n : ℕ), bitEncode (x, List.replicate n true) = w ∧ L x n = true}

/-- **Compressibility within a set of bitstrings.** Let $L$ be a parametric problem and $A$ a set
of bitstrings. $L$ is compressible within $A$ when there are a polynomial $p$ with natural-number
coefficients and a polynomial-time computable function $f$ from pairs of bitstrings to bitstrings
such that for every bitstring $x$ and every $n \in \mathbb{N}$,
$$|f(x, 1^n)| \le p(n) \quad\text{and}\quad
  \bigl(L(x, n) = \mathrm{true} \iff f(x, 1^n) \in A\bigr),$$
where $1^n$ is the bitstring of $n$ entries all true. Polynomial time is measured on the
canonical bitstring encoding of the pair $(x, 1^n)$, which is $\langle x, 1^n \rangle$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def CompressibleWithin (L : ParamProblem) (A : Set (List Bool)) : Prop :=
  ∃ p : Polynomial ℕ, ∃ f : List Bool × List Bool → List Bool, IsPolyTime f ∧
    ∀ (x : List Bool) (n : ℕ), (f (x, List.replicate n true)).length ≤ p.eval n ∧
      (L x n = true ↔ f (x, List.replicate n true) ∈ A)

/-- **Compressible parametric problems.** A parametric problem $L$ is compressible when there is a
set $A$ of bitstrings such that $L$ is compressible within $A$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def Compressible (L : ParamProblem) : Prop :=
  ∃ A : Set (List Bool), CompressibleWithin L A

/-- **Self-compressible parametric problems.** A parametric problem $L$ is self-compressible when
$L$ is compressible within its own language, the set of bitstrings $\langle x, 1^n \rangle$ with
$L(x, n) = \mathrm{true}$, where $\langle x, 1^n \rangle$ is the canonical bitstring encoding of
the pair of $x$ and the bitstring $1^n$ of $n$ entries all true.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def SelfCompressible (L : ParamProblem) : Prop :=
  CompressibleWithin L (paramLang L)

/-- **Probabilistic compressibility with error $\varepsilon$.** Let
$\varepsilon : \mathbb{N} \to \mathbb{R}$, let $L$ be a parametric problem and $A$ a set of
bitstrings. $L$ is probabilistically compressible with error $\varepsilon$ within $A$ when there
are polynomials $p$ and $q$ with natural-number coefficients and a polynomial-time computable
function $f$, from a pair $(x, 1^n)$ of bitstrings and a random bitstring $r$ to bitstrings, such
that for every bitstring $x$ and every $n \in \mathbb{N}$ the number $c$ of bitstrings $r$ of
length $q(|x| + n)$ with
$$|f((x, 1^n), r)| \le p(n) \quad\text{and}\quad
  \bigl(L(x, n) = \mathrm{true} \iff f((x, 1^n), r) \in A\bigr)$$
satisfies $c \ge (1 - \varepsilon(|x|)) \cdot 2^{q(|x| + n)}$. That is, for a uniformly random
$r$ of length $q(|x| + n)$, both conditions hold with probability at least $1 - \varepsilon(|x|)$.
Here $1^n$ is the bitstring of $n$ entries all true.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def ProbabilisticallyCompressibleWithin (ε : ℕ → ℝ) (L : ParamProblem)
    (A : Set (List Bool)) : Prop :=
  ∃ p q : Polynomial ℕ, ∃ f : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime f ∧
    ∀ (x : List Bool) (n : ℕ),
      (1 - ε x.length) * 2 ^ q.eval (x.length + n) ≤
        (Set.ncard {r : Fin (q.eval (x.length + n)) → Bool |
          (f ((x, List.replicate n true), List.ofFn r)).length ≤ p.eval n ∧
            (L x n = true ↔ f ((x, List.replicate n true), List.ofFn r) ∈ A)} : ℝ)

/-- **Errorless compressibility.** A parametric problem $L$ is errorless compressible within a set
$A$ of bitstrings when $L$ is probabilistically compressible within $A$ with error the constant
function $0$: both conditions, $|f((x, 1^n), r)| \le p(n)$ and
$L(x, n) = \mathrm{true} \iff f((x, 1^n), r) \in A$, hold with probability at least $1$, that is,
for every random bitstring $r$ of length $q(|x| + n)$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def ErrorlessCompressibleWithin (L : ParamProblem) (A : Set (List Bool)) : Prop :=
  ProbabilisticallyCompressibleWithin 0 L A

/-- **Compressibility with advice.** Let $s : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$, let $L$
be a parametric problem and $A$ a set of bitstrings. $L$ is compressible within $A$ with advice
$s$ when there are a polynomial $p$ with natural-number coefficients, a polynomial-time
computable function $f$ from a pair $(x, 1^n)$ of bitstrings and an advice bitstring to
bitstrings, and bitstrings $\mathrm{adv}(m, n)$ of length exactly $s(m, n)$ for all
$m, n \in \mathbb{N}$, such that for every bitstring $x$ and every $n \in \mathbb{N}$,
$$|f((x, 1^n), \mathrm{adv}(|x|, n))| \le p(n) \quad\text{and}\quad
  \bigl(L(x, n) = \mathrm{true} \iff f((x, 1^n), \mathrm{adv}(|x|, n)) \in A\bigr).$$
So the advice depends only on $|x|$ and $n$, and polynomial time is measured on the whole input,
advice included. Here $1^n$ is the bitstring of $n$ entries all true.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def CompressibleWithinWithAdvice (s : ℕ → ℕ → ℕ) (L : ParamProblem)
    (A : Set (List Bool)) : Prop :=
  ∃ p : Polynomial ℕ, ∃ f : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime f ∧
    ∃ adv : ℕ → ℕ → List Bool, (∀ m n, (adv m n).length = s m n) ∧
      ∀ (x : List Bool) (n : ℕ),
        (f ((x, List.replicate n true), adv x.length n)).length ≤ p.eval n ∧
          (L x n = true ↔ f ((x, List.replicate n true), adv x.length n) ∈ A)

/-- **Non-uniform compressibility.** A parametric problem $L$ is non-uniformly compressible within
a set $A$ of bitstrings when there is a polynomial $P(m, n)$ in two variables with natural-number
coefficients such that $L$ is compressible within $A$ with advice $s(m, n) = P(m, n)$, where $m$
stands for the length $|x|$ of the instance and $n$ for the parameter.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def NonUniformlyCompressibleWithin (L : ParamProblem) (A : Set (List Bool)) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℕ,
    CompressibleWithinWithAdvice (fun m n => MvPolynomial.eval ![m, n] P) L A

open Classical in
/-- **Parametric SAT.** The parametric problem SAT holds at a bitstring $x$ and $n \in \mathbb{N}$
exactly when $x$ is the code of a CNF formula $\varphi$ that is satisfiable and has at most $n$
variables, the variables of $\varphi$ being the variable indices that occur in its literals.
Writing $1$ for true and $0$ for false, the code of a formula with clauses $C_1, \dots, C_k$ is
$1^k\,0$ followed by the codes of $C_1, \dots, C_k$; the code of a clause with literals
$\ell_1, \dots, \ell_j$ is $1^j\,0$ followed by the codes of $\ell_1, \dots, \ell_j$; and the
code of a literal $(v, b)$ of variable index $v$ and polarity $b$ is the binary expansion of $v$,
least significant bit first and empty for $v = 0$, with each bit $c$ written as $1\,c$ and then a
$0$, followed by the bit $b$. These are the codes of the SAT language of the Cook–Levin theorem.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
noncomputable def parametricSat : ParamProblem := fun x n =>
  decide (∃ φ : CNF, encodeCNF φ = x ∧ CNFSat φ ∧ (CNF.vars φ).card ≤ n)

/-- **Parametric vertex cover.** The parametric problem VC holds at a bitstring $x$ and
$n \in \mathbb{N}$ exactly when, writing $1$ for true and $0$ for false, $x = 1^k\,0\,1^m\,0\,b$
for natural numbers $k$ and $m$ and a list of bits $b$ with one entry for each pair
$i < j < m$, such that $n = k \lceil \log_2 m \rceil$ and the graph on $\{0, \dots, m - 1\}$
given by $b$ has a vertex cover of at most $k$ vertices. In that graph, distinct $i$ and $j$ are
adjacent when the bit of the pair $\{i, j\}$ is true, the pairs being listed with $i$ ascending
and, for each $i$, $j$ descending. Here $\lceil \log_2 m \rceil$ is the least $e \in \mathbb{N}$
with $m \le 2^e$, which is $0$ for $m \le 1$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
noncomputable def parametricVertexCover : ParamProblem := fun x n =>
  kgDec (fun m k G => n = k * Nat.clog 2 m ∧
    ∃ S : Finset (Fin m), S.card ≤ k ∧ G.IsVertexCover (S : Set (Fin m))) x

/-- **Parametric clique.** The parametric problem Clique holds at a bitstring $x$ and
$n \in \mathbb{N}$ exactly when, writing $1$ for true and $0$ for false, $x = 1^k\,0\,1^m\,0\,b$
for natural numbers $k$ and $m$ and a list of bits $b$ with one entry for each pair
$i < j < m$, such that $n = k \lceil \log_2 m \rceil$ and the graph on $\{0, \dots, m - 1\}$
given by $b$ has a clique of exactly $k$ vertices. In that graph, distinct $i$ and $j$ are
adjacent when the bit of the pair $\{i, j\}$ is true, the pairs being listed with $i$ ascending
and, for each $i$, $j$ descending. Here $\lceil \log_2 m \rceil$ is the least $e \in \mathbb{N}$
with $m \le 2^e$, which is $0$ for $m \le 1$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
noncomputable def parametricClique : ParamProblem := fun x n =>
  kgDec (fun m k G => n = k * Nat.clog 2 m ∧ ∃ S, G.IsNClique k S) x

open Classical in
/-- **Parametric OR-SAT.** The parametric problem OR-SAT holds at a bitstring $x$ and
$n \in \mathbb{N}$ exactly when $x$ is the canonical bitstring encoding of a list
$(w_1, \dots, w_t)$ of bitstrings, each $w_i$ the code, as in parametric SAT, of a CNF formula
$\varphi_i$, such that some $\varphi_i$ is satisfiable and every code has length
$|w_i| \le n$. The collection $\{\varphi_i\}$ is given as this list, and the size of a formula
is the length of its code.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
noncomputable def parametricOrSat : ParamProblem := fun x n =>
  decide (∃ φs : List CNF, bitEncode (φs.map encodeCNF) = x ∧ (∃ φ ∈ φs, CNFSat φ) ∧
    ∀ φ ∈ φs, (encodeCNF φ).length ≤ n)

open Classical in
/-- **Parametric dominating set.** The parametric problem Dominating Set holds at a bitstring $x$
and $n \in \mathbb{N}$ exactly when $x$ decodes, under the canonical bitstring encoding, to a
triple $(m, E, K)$ of natural numbers $m$, $K$ and a list $E$ of pairs of natural numbers such
that $n = K \lceil \log_2 m \rceil$, $E$ has no repeated entries, every pair $(u, v) \in E$
satisfies $u < m$, $v < m$, $u \ne v$ and $(v, u) \notin E$, and the graph on
$\{0, \dots, m - 1\}$ in which distinct $i$ and $j$ are adjacent when $(i, j)$ or $(j, i)$
belongs to $E$ has a set $S$ of at most $K$ vertices such that every vertex lies in $S$ or is
adjacent to a vertex of $S$. Bitstrings that do not decode are rejected. Here
$\lceil \log_2 m \rceil$ is the least $e \in \mathbb{N}$ with $m \le 2^e$, which is $0$ for
$m \le 1$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
noncomputable def parametricDominatingSet : ParamProblem := fun x n =>
  match bitDecode (α := DominatingSet.DominatingSetInstance) x with
  | some i => decide (n = i.2.2 * Nat.clog 2 i.1 ∧ DominatingSet.WellFormed i ∧
      DominatingSet.DominatingSetFeasible i)
  | none => false

open Classical in
/-- **Parametric integer programming.** The parametric problem Integer Programming holds at a
bitstring $x$ and $n \in \mathbb{N}$ exactly when $x$ decodes, under the canonical bitstring
encoding, to an instance $(d, X, c, B)$, with every integer written as a pair $(a, a')$ of
natural numbers standing for $a - a'$, such that every constraint tuple of $X$ and the objective
tuple $c$ have length $d$, and there is a list $y$ of $d$ pairs of natural numbers whose
canonical bitstring encoding has length at most $n$ and such that the tuple
$\bar y \in \mathbb{Z}^d$ of the integers it stands for satisfies $u \cdot \bar y \le b$ for every
constraint $(u, b) \in X$ and $c \cdot \bar y \ge B$. Bitstrings that do not decode are
rejected.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
noncomputable def parametricIntegerProgramming : ParamProblem := fun x n =>
  match bitDecode (α := IntegerProgramming.IntegerProgrammingInstance) x with
  | some i => decide (IntegerProgramming.WellFormed i ∧ ∃ y : List (ℕ × ℕ),
      (bitEncode y).length ≤ n ∧ y.length = i.1 ∧
      (∀ u ∈ i.2.1, IntegerProgramming.dot u.1 (y.map IntegerProgramming.toInt) ≤
        IntegerProgramming.toInt u.2) ∧
      IntegerProgramming.toInt i.2.2.2 ≤
        IntegerProgramming.dot i.2.2.1 (y.map IntegerProgramming.toInt))
  | none => false

/-- **W-reductions.** A parametric problem $L_1$ W-reduces to a parametric problem $L_2$ when there
are a polynomial-time computable function $f$ from pairs of bitstrings to pairs of bitstrings and
polynomials $p_1$, $p_2$ with natural-number coefficients such that for every bitstring $x$ and
every $n_1 \in \mathbb{N}$ there are a bitstring $y$ and $n_2 \in \mathbb{N}$ with
$$f(x, 1^{n_1}) = (y, 1^{n_2}), \quad |y| \le p_1(n_1 + |x|), \quad n_2 \le p_2(n_1),
  \quad\text{and}\quad \bigl(L_2(y, n_2) = \mathrm{true} \iff L_1(x, n_1) = \mathrm{true}\bigr),$$
where $1^k$ is the bitstring of $k$ entries all true. Polynomial time is measured on the
canonical bitstring encodings of the pairs, which are $\langle x, 1^{n_1} \rangle$ and
$\langle y, 1^{n_2} \rangle$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
def WReduces (L₁ L₂ : ParamProblem) : Prop :=
  ∃ f : List Bool × List Bool → List Bool × List Bool, IsPolyTime f ∧
    ∃ p₁ p₂ : Polynomial ℕ, ∀ (x : List Bool) (n₁ : ℕ), ∃ (y : List Bool) (n₂ : ℕ),
      f (x, List.replicate n₁ true) = (y, List.replicate n₂ true) ∧
        y.length ≤ p₁.eval (n₁ + x.length) ∧ n₂ ≤ p₂.eval n₁ ∧
        (L₂ y n₂ = true ↔ L₁ x n₁ = true)

/-- **W-reductions transfer compressibility.** For all parametric problems $L_1$ and $L_2$, if
$L_1$ W-reduces to $L_2$ and $L_2$ is compressible, then $L_1$ is compressible.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
public theorem_wanted compressible_of_wReduces {L₁ L₂ : ParamProblem}
    (h : WReduces L₁ L₂) (h₂ : Compressible L₂) : Compressible L₁

/-- **OR-SAT W-reduces to Clique.** The parametric problem OR-SAT (lists of codes of CNF
formulas, some of them satisfiable, each code of length at most the parameter) W-reduces to the
parametric problem Clique (graphs on $m$ vertices with a clique of $k$ vertices, with parameter
$k \lceil \log_2 m \rceil$).

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
public theorem_wanted wReduces_parametricOrSat_parametricClique :
    WReduces parametricOrSat parametricClique

/-- **Clique W-reduces to SAT.** The parametric problem Clique (graphs on $m$ vertices with a
clique of $k$ vertices, with parameter $k \lceil \log_2 m \rceil$) W-reduces to the parametric
problem SAT (satisfiable CNF formulas with at most as many variables as the parameter).

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
public theorem_wanted wReduces_parametricClique_parametricSat :
    WReduces parametricClique parametricSat

/-- **SAT W-reduces to Dominating Set.** The parametric problem SAT (satisfiable CNF formulas with
at most as many variables as the parameter) W-reduces to the parametric problem Dominating Set
(well-formed graphs on $m$ vertices with a dominating set of at most $K$ vertices, with parameter
$K \lceil \log_2 m \rceil$).

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
public theorem_wanted wReduces_parametricSat_parametricDominatingSet :
    WReduces parametricSat parametricDominatingSet

/-- **SAT W-reduces to Integer Programming.** The parametric problem SAT (satisfiable CNF formulas
with at most as many variables as the parameter) W-reduces to the parametric problem Integer
Programming (well-formed integer programs with an integer solution whose canonical bitstring
encoding is at most as long as the parameter).

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
public theorem_wanted wReduces_parametricSat_parametricIntegerProgramming :
    WReduces parametricSat parametricIntegerProgramming

/-- **VC is self-compressible.** The parametric problem VC (graphs on $m$ vertices with a vertex
cover of at most $k$ vertices, with parameter $k \lceil \log_2 m \rceil$) is self-compressible: it
is compressible within its own language, the set of bitstrings $\langle x, 1^n \rangle$ with
$\mathrm{VC}(x, n) = \mathrm{true}$.

Source: Lance Fortnow and Rahul Santhanam, "Infeasibility of Instance Compression and Succinct
PCPs for NP", *Journal of Computer and System Sciences* 77(1), 2011, pp. 91–106,
https://doi.org/10.1016/j.jcss.2010.06.007, read in the authors' version of March 19, 2010
<https://lance.fortnow.com/papers/files/compress.pdf>, whose numbering is cited (Definitions 2.1
to 2.10, Proposition 2.11, Theorem 2.12, Proposition 2.13, Theorem 1.2). -/
public theorem_wanted selfCompressible_parametricVertexCover :
    SelfCompressible parametricVertexCover

end MetaMathlibExt.Complexity.InstanceCompression

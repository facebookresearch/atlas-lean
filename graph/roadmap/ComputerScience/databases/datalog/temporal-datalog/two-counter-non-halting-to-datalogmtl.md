# Two-counter non-halting reduces to datalogMTL consistency with diamond heads

Use [deterministic two-register Minsky programs](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
with labels $1,\ldots,n$ for $n\ge 1$. Label $1$ is the entry and $n$ is the
halt label, with no outgoing instruction. Each other label has one instruction,
an increment or a zero test with decrement on the positive branch, with targets
among these labels. The counters start at zero. Halting means reaching label
$n$ in finitely many steps, with no restriction on the final counter values;
this includes zero steps if $n=1$.

Write $Z$ for proposition number $0$ and $P_i$ for proposition number $i\ge 1$.
Fix the data instance

$$
\mathcal D_0=\{P_1@[0,0],\ Z@(1,2),\ Z@(3,4)\}.
$$

There is a computable map sending each such machine $M$ to a
[propositional datalogMTL$^\Diamond$ program](datalogmtl-diamond-inputs.md)
$\Pi_M$ containing the constraint $\bot\leftarrow P_n$, such that

$$
(\Pi_M,\mathcal D_0)\text{ is consistent}
\quad\Longleftrightarrow\quad
M\text{ never reaches label }n\text{ from }(1,0,0).
$$

Here [consistency](datalogmtl-diamond-consistency.md) ranges over the entire
real line. The map operates on finite descriptions of machines and programs;
it does not take a run as input.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Inputs for propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-inputs.md)
- [Consistency of propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-consistency.md)

## Proof depends on

None.

## Expansion

The remaining prerequisites are a specification of the instruction and
counter markers in each block $[4m,4m+4)$ for $m\in\mathbb N$, the effective
rule construction (including marker copying and fresh points for increments),
and its two correctness statements: existence of a model for a non-halting run
and exclusion of every model for a halting run.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), proof of Theorem 10 (not read; unverified).

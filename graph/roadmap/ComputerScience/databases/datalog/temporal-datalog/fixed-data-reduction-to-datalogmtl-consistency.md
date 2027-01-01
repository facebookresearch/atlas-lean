# Two-counter non-halting reduces to datalogMTL consistency with fixed data

Let $M$ range over the [deterministic two-counter machines](two-counter-configurations-in-time-blocks.md)
with labels $1,\ldots,n$ for $n\ge 1$, entry label $1$, and halt label $n$.
Each other label has one increment or one zero test with decrement on
the positive branch. Both counters start at zero.

The map from $M$ to the [propositional datalogMTL$^\Diamond$ program](diamond-rules-for-two-counter-instructions.md)
$\Pi_M$ containing $\bot\leftarrow P_n$ is computable on finite
descriptions. Its input is the labeled instruction table. It requires
no run as input. Fix the data instance

$$
\mathcal D_0=\{P_1@[0,0],\ Z@(1,2),\ Z@(3,4)\},
$$

where $Z$ has number $0$ and $P_i$ has number $i$ for $i\ge 1$. Then

$$
(\Pi_M,\mathcal D_0)\text{ is consistent on }\mathbb R
\quad\Longleftrightarrow\quad
M\text{ never reaches label }n\text{ from }(1,0,0).
$$

Reaching $n$ in finitely many steps counts as halting regardless of the
final counter values, including zero steps when $n=1$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Inputs for propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-inputs.md)
- [Consistency of propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-consistency.md)
- [Two-counter configurations in real-time blocks](two-counter-configurations-in-time-blocks.md)
- [Diamond rules for two-counter instructions](diamond-rules-for-two-counter-instructions.md)

## Proof depends on

- [A real-time model for a non-halting run](model-for-an-infinite-counter-run.md)
- [Halting excludes every real-time model](halting-excludes-a-real-time-model.md)

## Expansion

Check the effective translation on finite descriptions, including fresh
predicate numbers and binary endpoints. Verify both directions for the
same program and data. The correspondence of the explicit rules here
with the cited proof remains unverified.

## Sources

The equivalence for the [explicit rules](diamond-rules-for-two-counter-instructions.md) is derived here.

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), proof of Theorem 10 (not read; unverified).

# Two-counter configurations in real-time blocks

Let $M$ be a deterministic [two-register Minsky program](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
with labels $1,\ldots,n$, where $n\ge 1$. The entry label is $1$.
Label $n$ has no outgoing instruction. Each other label has one instruction,
either an increment or a zero test with decrement on the positive branch.
All targets are labels of $M$. The initial configuration is $(1,0,0)$.
Reaching label $n$ with any counter values counts as halting, including
at step zero when $n=1$.

Write $Z$ for nullary predicate number $0$ and $P_i$ for predicate number
$i\ge 1$. Use $P_1,\ldots,P_n$ for the labels and write $X$ for $P_{n+1}$.
Fix the data

$$
\mathcal D_0=\{P_1@[0,0],\ Z@(1,2),\ Z@(3,4)\}.
$$

Put $I_1=(1,2)$ and $I_2=(3,4)$. For each integer $m\ge 0$, block $m$ is
$[4m,4m+4)$ and its two counter intervals are $J_{m,r}=4m+I_r$ for
$r\in\{1,2\}$.

In an interpretation $V$ on $\mathbb R$, block $m$ represents configuration
$(i,k_1,k_2)$, with $1\le i\le n$ and $k_1,k_2\in\mathbb N$, when both
conditions hold.

- Among $P_1,\ldots,P_n$, exactly $P_i$ holds at $4m$.
- In each $J_{m,r}$, exactly $k_r$ distinct points carry $X$. The predicate
  $Z$ holds at precisely the remaining points of that interval.

Representation leaves $X$ and $Z$ unrestricted outside the two open
intervals of this block and tests the labels only at the block start.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Time intervals and metric ranges](datalogmtl-time-intervals.md)
- [Inputs for propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-inputs.md)
- [Truth of a propositional metric atom on the real line](datalogmtl-real-time-truth.md)

## Proof depends on

None.

## Expansion

Check the translation of the two open intervals at a block boundary.
Distinguish the positive data facts from the exact partition of each
counter interval required for representation.

## Sources

The block convention is defined here for the reduction with fixed data.

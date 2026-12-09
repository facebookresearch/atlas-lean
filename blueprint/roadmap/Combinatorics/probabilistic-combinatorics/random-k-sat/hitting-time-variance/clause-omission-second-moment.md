# Second moment of the delay from omitting one clause

Fix an integer $k\ge3$ and a real $B>0$. For $n\ge2k$, draw independent uniform proper $k$-clauses on $n$ variables. Let $L=\lfloor Bn\rfloor\ge1$. Write $T$ for the first unsatisfiable prefix length stopped at $L$. For $1\le i\le L$, let $T^{(i)}$ be the same stopping time with clause $i$ ignored: prefix $m$ still ends at position $m$. Both times equal $L$ if no earlier prefix fails.

The delay $D_i=T^{(i)}-T$ satisfies

$$
\mathbb E[D_i^2]\le K_{k,B} h_k(L),\qquad
h_3(L)=1+\log L,\qquad h_k(L)=1\quad(k\ge4),
$$

with a finite constant $K_{k,B}$ independent of $n$ and $i$.

## Proof idea

The delay counts prefix lengths below $L$ at which restoring clause $i$ destroys satisfiability. Conditioning on which other clauses meet its variables separates shorter-clause tests from fresh clauses. The lifetime bound controls how long the tests can matter; averaging over incidences and collisions gives the squared-delay estimate.

## Depends on

- [Proper-clause streams, survival and first failure](../proper-clause-stream-and-survival.md)

## Proof depends on

- [Lifetime bound from shorter clauses](lifetime-bound-from-shorter-clauses.md)

## Sources

- OpenAI, [the two index-preserving stopping times](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/FiniteVariance.lean#L123-L131), [the logarithmic factor](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/WeightedRewards.lean#L222), and [`deletion_square_density`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/CappedUpper.lean#L13-L27), with $M=L-1$.
- OpenAI, [*Variance of the Random k-SAT Hitting Time*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026/article.pdf), equation (3.3), Proposition 4.3 and §4.4.

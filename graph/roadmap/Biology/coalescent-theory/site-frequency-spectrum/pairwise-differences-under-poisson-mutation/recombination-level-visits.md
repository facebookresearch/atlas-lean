# Mean number of visits to a lineage count before absorption

Fix a real $\rho>0$ and integers $m,k\ge 2$. Let $X$ be the
[stopped jump chain](recombination-line-count-jump-chain.md) for recombination parameter $\rho$.
Use $\mathbb P_i$ and $\mathbb E_i$ for probability and expectation starting at $i\ge 2$.
Let $N_k$ count all indices $r\ge 0$ with $X_r=k$, including the initial visit if $m=k$.
Write $H_k$ for the first such index and $H_k^+$ for the first strictly positive one, using
$\infty$ when there is no such index. Put $a_k=\mathbb P_k(H_k^+=\infty)$.

Under $\mathbb P_m$, conditional on $H_k<\infty$, the visit count $N_k$ has the
[geometric law on the positive integers](../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)
with success probability $a_k$. Its **unconditional** mean is

$$
\mathbb E_m N_k=\frac{\mathbb P_m(H_k<\infty)}{a_k}.
$$

## Depends on

- [Stopped jump chain of the ancestral line count with recombination](recombination-line-count-jump-chain.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Geometric number of trials](../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)

## Proof depends on

- [Hitting and escaping a lineage count before absorption](recombination-level-hitting.md)
- [Markov property, set-integral form](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-set-integral-shift.md)
- [Mean of the geometric law](../../../../Probability/distributions/discrete/geometric-distribution/has-sum-mul-geometric-trials-pmf.md)

## Sources

- Rick Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf#page=113), 2nd ed., Springer (2008), §3.4, proof of Theorem 3.10, p. 104 (conditional law and expectation of $N_k$).

# Mean time at a given lineage count before the grand common ancestor

Let $m,k\ge 2$ be integers and $\rho>0$ real. Start the
[ancestral line count with recombination](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md)
$K$ at $m$ and write $\mathbb E_m$ for expectation under this law. With $i\ge 2$ lines, the rates of
an increase and a decrease by one are $i\rho/2$ and $i(i-1)/2$, respectively. Let
$T_1=\inf\{s\ge 0:K_s=1\}$, with $\inf\varnothing=\infty$.

Let $S_k$ be the total time spent at $k$ lines before $T_1$, counting every visit:

$$
S_k=\int_0^{T_1}\mathbf 1_{\{K_s=k\}}\,ds.
$$

Then the mean occupation time of this level is

$$
\mathbb E_m S_k=2\frac{\rho^k}{k!}\sum_{j=2}^{\min(k,m)}\frac{(j-2)!}{\rho^j}.
$$

## Depends on

- [Ancestral line count with recombination](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md)
- [Jump-chain and holding-time law](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/has-minimal-ctmcinput-law.md)
- [Path of the minimal continuous-time chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/minimal-ctmcpath.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Nonnegative integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Nonexplosion and positive recurrence of the ancestral line count](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md)
- [Jump-and-holding-time construction of a minimal continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Stopped jump chain of the ancestral line count with recombination](recombination-line-count-jump-chain.md)
- [Hitting and escaping a lineage count before absorption](recombination-level-hitting.md)
- [Mean number of visits to a lineage count before absorption](recombination-level-visits.md)
- [Mean of the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md)
- [Monotone convergence for nonnegative integrals](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Sources

- Rick Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf#page=113), 2nd ed., Springer (2008), §3.4, proof of Theorem 3.10, pp. 103–104 (rates on p. 103 and the last display on p. 104 for $\mathbb E_m S_k$).

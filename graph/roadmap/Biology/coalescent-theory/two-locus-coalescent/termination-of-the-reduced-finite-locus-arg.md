# Termination of the reduced finite-locus ancestral recombination graph

Let $n \ge 1$ sequences be sampled at finitely many loci on a chromosome, with total scaled recombination rate $\rho \ge 0$ across the chromosome, and run the [marked whole-chromosome finite-locus ancestral recombination graph](marked-whole-chromosome-unreduced-finite-locus-a.md) together with its reduction map. Let $T_{\mathrm{GMRCA}}$ be the first time the whole-chromosome graph has a single lineage, and $\tau_{\mathrm{red}}$ the first time the reduced graph has every locus at its most recent common ancestor. Then $\tau_{\mathrm{red}} \le T_{\mathrm{GMRCA}}$ almost surely, and $\mathbb E\,T_{\mathrm{GMRCA}} < \infty$, so $\tau_{\mathrm{red}}$ is almost surely finite with finite mean.

The number of lineages of the whole-chromosome graph is the [ancestral line count with recombination](lineage-count-birth-death-chain-rho-0-positive-r.md): it jumps from $k$ to $k+1$ at rate $\rho k/2$ and to $k-1$ at rate $\binom k2$. For $\rho > 0$ this chain is positive recurrent, so its hitting time of $1$ from $n$ has finite mean; for $\rho = 0$ it is a pure death process absorbed at $1$, with mean absorption time $2(1 - 1/n)$, and then $\tau_{\mathrm{red}} = T_{\mathrm{GMRCA}}$ is the time to the most recent common ancestor of Kingman's coalescent. No recurrence is claimed for the number of lineages of the reduced graph.

## Depends on

- [Marked whole-chromosome (unreduced) finite-locus ARG and the reduction map](marked-whole-chromosome-unreduced-finite-locus-a.md)
- [The ancestral line count with recombination is positive recurrent](lineage-count-birth-death-chain-rho-0-positive-r.md)
- [Ancestral material and the empty terminal state of the reduced graph](coalescent-with-recombination-ancestral-material.md)
- [Time to the most recent common ancestor in Kingman's coalescent](../kingman-s-coalescent-and-watterson-s-estimator/tmrca.md)

## Proof depends on

- [Positive recurrence and mean return times for countable continuous-time Markov chains](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)
- [Integrability of Kingman's holding times](../kingman-s-coalescent-and-watterson-s-estimator/integrable-t.md)
- [Integrability of finite sums](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-finset-sum.md)
- [Mean time to the most recent common ancestor in Kingman's coalescent](../kingman-s-coalescent-and-watterson-s-estimator/integral-tmrca.md)
- [Agreement of real and extended expectations for nonnegative integrable random variables](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Monotonicity of nonnegative expectations under almost-sure order](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md)
- [Almost-sure finiteness of a nonnegative random variable with finite expectation](../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md)

## Expansion

A full proof page must still establish:

- resolution of every locus under the reduction map at $T_{\mathrm{GMRCA}}$, with $\tau_{\mathrm{red}} \le T_{\mathrm{GMRCA}}$ pathwise and equality when $\rho = 0$;
- the bound $\mathbb E\,\tau_{\mathrm{red}} \le \mathbb E_n T_1 < \infty$ for every $n \ge 1$ and $\rho \ge 0$, where $T_1$ is the first time the whole-chromosome line count started at $n$ hits $1$.

## Sources

- R. C. Griffiths and P. Marjoram, "An ancestral recombination graph", 1997, <https://research.monash.edu/en/publications/an-ancestral-recombination-graph/>
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, 2008, Chapter 3, <https://rd.springer.com/book/10.1007/978-0-387-78168-6>

# Finite-horizon fluid limit of supermarket occupancy

Fix $0<\lambda<1$ and an integer $d\ge2$, independent of $n$. Consider
$n$ FIFO queues with independent unit-mean exponential service times and a
Poisson arrival stream of rate $\lambda n$. Each arrival samples $d$ queues
independently and uniformly with replacement and joins a shortest sampled
queue. Use the uniform tie convention of the linked model; Mitzenmacher
allows arbitrary tie breaking.

Let $q^{(n)}(t)$ record the fractions of queues of length at least $i$, for
$i\ge1$. Take starting configurations whose initial profiles satisfy

$$
\|q^{(n)}(0)-a\|_1\longrightarrow 0\qquad (n\to\infty)
$$

for a fixed $a\in Y$, the space of summable occupancy profiles. In particular,
the empty start corresponds to $a=0$.

For every fixed $0<T<\infty$, the laws of $q^{(n)}$ on $[0,T]$ converge
weakly to the point mass at the unique solution $q$ of the supermarket
equations starting at $a$. The path space is $D([0,T],Y)$ with the Skorokhod
$J_1$ topology, using the $\ell^1$ metric on $Y$.

## Depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Mean of the exponential law](../../../../Probability/distributions/continuous/exponential-distribution/integral-id-exp-measure.md): the service law at rate one.
- [Summable occupancy profiles for the supermarket model](summable-supermarket-occupancy-profiles.md)
- [Well-posedness of the supermarket equations on summable profiles](well-posedness-of-the-supermarket-equations.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Probability measures on a Polish space form a Polish space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md): the definition of the weak topology on laws.
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Lipschitz bound for the supermarket drift](lipschitz-bound-for-the-supermarket-drift.md)

## Expansion

Supply the process limit for the countably many queue thresholds. A truncation
argument must control the discarded tail on $[0,T]$ and justify passage from
the truncated dynamics to the full equations.
[Kurtz's law of large numbers for density-dependent chains](../../../../Probability/markov-chains/density-dependent-markov-chains/kurtz-law-of-large-numbers-for-density-dependent.md)
uses finitely many jump directions. Mitzenmacher's Appendix likewise fixes
the dimension in Theorem 7 and explicitly distinguishes the supermarket case
on p. 1102. Its almost-sure conclusion is not the mode asserted here.

## Sources

- D. Rutten and D. Mukherjee, [*Load Balancing Under Strict Compatibility Constraints*](https://www.debankur-mukherjee.com/publication/rm20), *Mathematics of Operations Research*, Articles in Advance (2022), §§1.2 and 2, pp. 2, 5–6 (fully flexible model), §3.1, Remark 1 and Theorem 1, (3), pp. 6, 8 (initial condition and path limit), and §4.1.4, p. 12 (complete bipartite case). The latter cites T. G. Kurtz, *Approximation of Population Processes*, SIAM (1981), Chapter 8 (not read; unverified).
- M. Mitzenmacher, [*The Power of Two Choices in Randomized Load Balancing*](https://www.eecs.harvard.edu/~michaelm/postscripts/tpds2001.pdf), *IEEE Transactions on Parallel and Distributed Systems* 12(10) (2001), §2.1, (1), p. 1096 (queueing conventions and equations), §3.1, p. 1100 and Appendix, pp. 1102–1103, Theorem 7 and (8) (scope of the density-dependent approximation).

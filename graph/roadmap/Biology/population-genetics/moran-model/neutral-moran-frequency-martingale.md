# Neutral Moran frequency is a martingale

Fix a positive integer $N$ and an initial mutant count $x\in\{0,\ldots,N\}$.
Let $X^{(N)}$ be the count on the neutral Moran pair clock, with both jump
rates $i(N-i)/2$ at each interior count $i$ and absorbing endpoints.
Write $F_t=X^{(N)}_t/N$ and $\mathcal F_s=\sigma(X^{(N)}_v:0\le v\le s)$.

The frequency $F$ is a bounded martingale in this natural filtration.
For all real $0\le s\le t$,

$$\mathbb E_x[F_t]=x/N,\qquad
\mathbb E_x[F_t\mid\mathcal F_s]=F_s\quad\text{almost surely}.$$

The variables are integrable since $0\le F_t\le 1$. The assertion includes
$N=1$ and starts at either absorbing endpoint.

## Depends on

- [The pair clock for neutral Moran replacements](neutral-moran-pair-clock.md)
- [Mutant count generator on the Moran pair clock](neutral-moran-count-generator.md)
- [Moran rate matrix](../selection-migration-and-transmission/fitness-landscapes/moran-rate-matrix.md)
- [Path law of the finite chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md)
- [Natural filtration](../../../Probability/stochastic-processes/filtrations/filtration-natural.md)
- [Martingale indexed by a preordered set](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [The all-mutant sampling matrix](moran-sampling-matrix.md)
- [Ancestral counts on the Moran pair clock](neutral-moran-ancestry.md)
- [Finite neutral Moran sampling duality with a single draw](neutral-moran-sampling-duality.md)
- [Conditional expectation from the whole past of a finite chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/cond-exp-ctmc-path-measure.md)

## Sources

- R. Alkemper and M. Hutzenthaler, [*Graphical Representation of Some Duality Relations in Stochastic Population Models*](https://arxiv.org/abs/0706.3852v1), Electronic Communications in Probability 12 (2007), 206–220, proof of Theorem 4.1, p. 9, (4.3) and (4.6)–(4.7). The count here is their $Z^N$ with $u=0$, $\beta=N/2$, measured as a fraction of $N$.

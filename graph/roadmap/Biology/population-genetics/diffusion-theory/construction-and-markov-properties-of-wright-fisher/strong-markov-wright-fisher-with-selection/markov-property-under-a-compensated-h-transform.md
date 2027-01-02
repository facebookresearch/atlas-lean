# Markov property under a compensated $h$-transform

Let $X$ be a time-homogeneous Markov process with càdlàg paths in a compact metric space $E$.
Write $P_x$ for its law starting at $x\in E$, $\mathbb E_x$ for expectation under $P_x$ and
$\mathcal F_s=\sigma(X_r:0\le r\le s)$ for its natural filtration. Suppose its transition
semigroup on the continuous real functions $C(E)$ is Feller: it is strongly continuous in the
supremum norm, consists of positive contractions and fixes the constant function $1$.
Let $G$ be its generator and let $h$ be a function in its domain $D(G)$ with $h(x)>0$ for every $x\in E$.

For $u\ge 0$, $x\in E$ and $f\in C(E)$ put

$$
M_u=\frac{h(X_u)}{h(X_0)}\exp\!\left(-\int_0^u \frac{Gh}{h}(X_r)\,dr\right),
\qquad T^h_u f(x)=\mathbb E_x[M_u f(X_u)].
$$

For each $t\ge 0$ the measure $Q^h_{x,t}$ on $\mathcal F_t$ with density $M_t$ relative to
$P_x$ is a probability measure. For every $0\le s\le t$ and $f\in C(E)$ the conditional
expectations under the original and changed laws satisfy

$$
\mathbb E_x\!\left[\frac{M_t}{M_s}f(X_t)\,\middle|\,\mathcal F_s\right]
= T^h_{t-s} f(X_s) \qquad P_x\text{-almost surely},
$$

$$
\mathbb E_{Q^h_{x,t}}[f(X_t)\mid\mathcal F_s]
= T^h_{t-s} f(X_s) \qquad Q^h_{x,t}\text{-almost surely}.
$$

## Depends on

- [Strongly continuous contraction semigroups, generators and cores](../../../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [Càdlàg paths on bounded time intervals](../../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Integrating against a measure with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)

## Proof depends on

- [Feller processes solve the martingale problem of their generator](../../../../../Probability/markov-chains/martingale-problems/feller-markov-processes-solve-their-martingale-p.md)
- [Exponential martingale of a positive test function in a martingale problem](../../../../../Probability/markov-chains/martingale-problems/exponential-martingale-for-positive-test-functio.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Tower property of conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Taking out what is known](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Uniqueness of the conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Conditional Bayes formula under an absolutely continuous change of measure](../../../../../Probability/foundations/conditional-expectation-and-conditioning/cond-exp-bayes-density.md)

## Sources

- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://doi.org/10.1214/009117904000000090), *The Annals of Probability* 32 (2004), 2179–2221, §1.4, Lemma 3, and §2.3.3, proof of Lemma 3, (2.49)–(2.51) and the conditional expectation immediately following (2.51), p. 28 of the electronic reprint (arXiv:math/0410113v1).

# Almost sure tracking of the rescaled ODE

Assume (A1), (A2) and (TS) for the Borkar-Meyn recursion and let $\mathbb E\|X_0\|^2<\infty$. For each fixed block length parameter $T>0$, let $\varphi$ be the rescaled interpolation and $\widehat\varphi$ the path obtained by restarting the scaled ODE on each block. Almost surely,

$$
\lim_{t\to\infty}\|\varphi(t)-\widehat\varphi(t)\|=0
\qquad\text{and}\qquad
\sup_{t\ge 0}\|\varphi(t)\|<\infty.
$$

## Depends on

- [Borkar-Meyn hypotheses for synchronous stochastic approximation](borkar-meyn-hypotheses.md)
- [Block rescaling of stochastic approximation](block-rescaling-of-stochastic-approximation.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Almost everywhere](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Second moments and the rescaled noise martingale](second-moments-and-rescaled-martingale.md)
- [Martingale almost-sure convergence theorem](../../../../../../Probability/martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md) (coordinatewise).

## Expansion

The proof needs pages for two steps of Borkar and Meyn, §4.1:

- a deterministic bound $\|\widehat\varphi(t)\|\le\bar C$ for all $t\ge 0$, uniform in the initial state (Lemma 4.2 and its proof, p. 461);
- the discrete Bellman-Gronwall bound for nonnegative sequences with $A(n+1)\le\beta+\sum_{k=0}^{n}\alpha(k)A(k)$ (Lemma 4.3(i) and its proof, pp. 461-462).

## Sources

- V. S. Borkar and S. P. Meyn, [*The O.D.E. Method for Convergence of Stochastic Approximation and Reinforcement Learning*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf), SIAM Journal on Control and Optimization 38(2) (2000), 447-469, Lemma 4.6(i)-(ii) and (4.3)-(4.4), pp. 463-464; Lemmas 4.2, 4.3(i) and 4.5(iv), pp. 461-463, for the path, error and martingale bounds.

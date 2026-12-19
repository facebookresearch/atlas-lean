# Two-timescale convergence of TDC

Theorem 2 of Sutton and coauthors makes the following claim for TDC in the linear TD
setting. Suppose the triples $(\phi_k,r_k,\phi'_k)$ are independent with a common law
and uniformly bounded second moments, and $A$ and $C$ are nonsingular. Take positive
step sizes $\alpha_k,\beta_k$ for $k\ge 0$ with

$$
\sum_{k=0}^\infty\alpha_k=\sum_{k=0}^\infty\beta_k=\infty,\qquad
\sum_{k=0}^\infty\alpha_k^2<\infty,\qquad \sum_{k=0}^\infty\beta_k^2<\infty,
\qquad \lim_{k\to\infty}\frac{\alpha_k}{\beta_k}=0.
$$

The claimed conclusion is $\theta_k\to\theta^*=A^{-1}b$ with probability one,
with $V_{\theta^*}=\Pi T V_{\theta^*}$.

## Expansion

- Separate the fast ODE with $\theta$ fixed, $\dot w=b-A\theta-Cw$, and its globally asymptotically stable equilibrium $w^*(\theta)=C^{-1}(b-A\theta)$, the auxiliary target in (7).
- Establish almost sure boundedness for the coupled iterates and tracking of $w^*(\theta_k)$ under the stated hypotheses, including control of the error in replacing $w_k$ by this target in (15).
- Give a proof route for the original coupled recursion. In the expected slow increment, $b-A\theta_k-\gamma\,\mathbb E[\phi'\phi^\top]w_k$, the reduction in (15) drops the term $-\gamma\,\mathbb E[\phi'\phi^\top](w_k-w^*(\theta_k))$; the condition $\alpha_k/\beta_k\to0$ alone does not make it negligible, and the linked two-timescale theorem assumes bounded iterates, so the route must control this term and prove boundedness of the pair.
- Separate the reduced slow ODE $\dot\theta=A^\top C^{-1}(b-A\theta)$ and its globally asymptotically stable equilibrium $\theta^*$ from the convergence argument for the sampled recursion.

## Depends on

- [Off-policy sampling for linear temporal-difference learning](off-policy-linear-td-sampling.md)
- [Mean-square projected Bellman error](mean-square-projected-bellman-error.md)
- [TD update with gradient correction](td-with-gradient-correction-update.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Inverse of a square matrix](../../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)

## Proof depends on

- [Quadratic form of the mean-square projected Bellman error](projected-bellman-error-quadratic-form.md)
- [Solution of a square system with invertible matrix](../../../../../LinearAlgebra/matrix-decompositions/unique-solutions-of-square-linear-systems/mul-vec-eq-iff-inv-mul-vec.md)
- [Natural filtration of a process](../../../../../Probability/stochastic-calculus/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Exponential stability of linear differential equations](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-differential-equations.md)
- [The ODE method for stability and convergence of stochastic approximation](../ode-method-two-timescale-and-actor-critic/ode-method-for-stochastic-approximation.md)
- [Two-timescale stochastic approximation](../ode-method-two-timescale-and-actor-critic/two-timescale-stochastic-approximation.md)

The Borkar-Meyn stability tests used in §6 concern the scaled fields $w\mapsto-Cw$ and
$\theta\mapsto-A^\top C^{-1}A\theta$, each with globally asymptotically stable origin.
The noise estimates there concern the conditional second moments of the centered
fast and reduced slow increments before step-size scaling, with bounds proportional to
$1+\|w_k\|^2+\|\theta_k\|^2$ and $1+\|\theta_k\|^2$, respectively. The reduced update
uses the fast equilibrium. Applying the two-timescale criterion requires checking
boundedness and the noise hypotheses for the original pair.

## Sources

- R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvári and E. Wiewiora, [*Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function Approximation*](https://icml.cc/2009/papers/546.pdf), ICML 2009, conference PDF, §3, (4); §4, (7), (9) and (10); §6, Theorem 2 and its ODE argument, (12) through (17), including the substitution in (15).

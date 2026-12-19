# Almost sure convergence of GTD2

Run GTD2 in the linear TD setting. The triples $(\phi_k,r_k,\phi'_k)$ are independent
with a common law and uniformly bounded second moments. Assume that both $A$ and $C$
are nonsingular. For a constant $\eta>0$ take step sizes satisfying

$$
0<\alpha_k,\beta_k\le 1,\qquad \beta_k=\eta\alpha_k\quad(k\ge 0),\qquad
\sum_{k=0}^\infty\alpha_k=\infty,\qquad \sum_{k=0}^\infty\alpha_k^2<\infty.
$$

Then $\theta_k$ converges with probability one to the TD fixed point
$\theta^*=A^{-1}b$, where $V_{\theta^*}=\Pi T V_{\theta^*}$.

## Depends on

- [Off-policy sampling for linear temporal-difference learning](off-policy-linear-td-sampling.md)
- [Mean-square projected Bellman error](mean-square-projected-bellman-error.md)
- [GTD2 update](gtd2-update.md)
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
- [Hurwitz matrix](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-hurwitz.md)
- [Exponential stability of linear differential equations](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-differential-equations.md)
- [The ODE method for stability and convergence of stochastic approximation](../ode-method-two-timescale-and-actor-critic/ode-method-for-stochastic-approximation.md)

The Borkar-Meyn ODE criterion as used in §5 takes the joint vector
$\rho=(w/\sqrt\eta,\theta)$, step $a_k=\sqrt\eta\,\alpha_k$
and affine drift $h(\rho)=G\rho+g$, with

$$
G=\begin{pmatrix}-\sqrt\eta\,C&-A\\ A^\top&0\end{pmatrix},
\qquad g=\begin{pmatrix}b\\0\end{pmatrix}.
$$

Its requirements are a Lipschitz drift, steps in $(0,1]$ with divergent sum and
summable squares, and martingale differences $M_{k+1}$ with conditional second moment
$\mathbb E[\|M_{k+1}\|^2\mid\mathcal F_k]\le c(1+\|\rho_k\|^2)$ for a constant $c>0$,
where $\mathcal F_k$ records the past before draw $k$ and $M_{k+1}$ is the sampled
drift minus its conditional mean. The scaled drift
$h_\infty(\rho)=\lim_{r\to\infty} h(r\rho)/r=G\rho$ must have
a globally asymptotically stable origin and $h$ a unique globally asymptotically
stable equilibrium. The matrix property used for these two ODEs is that $G$ is Hurwitz.

## Sources

- R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvári and E. Wiewiora, [*Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function Approximation*](https://icml.cc/2009/papers/546.pdf), ICML 2009, conference PDF, §3, (4); §5, Theorem 1, (11), the joint recursion and conditions (i) through (v) in its proof.

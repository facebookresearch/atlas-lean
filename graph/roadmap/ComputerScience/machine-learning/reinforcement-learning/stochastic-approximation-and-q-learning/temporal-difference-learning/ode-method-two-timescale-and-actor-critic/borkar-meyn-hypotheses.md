# Borkar-Meyn hypotheses for synchronous stochastic approximation

On a probability space with probability measure $\mathbb P$, let the iterates $X_n$ and noise terms $M_{n+1}$ be random vectors in the finite-dimensional Euclidean space $\mathbb R^d$ for $n\ge 0$. The synchronous recursion with drift $h:\mathbb R^d\to\mathbb R^d$ and deterministic positive steps $a_n$ is

$$
X_{n+1}=X_n+a_n\bigl(h(X_n)+M_{n+1}\bigr).
$$

**Drift (A1).** For $r>0$ write $h_r(x)=h(rx)/r$. The map $h$ is globally Lipschitz, and for every $x\in\mathbb R^d$ the limit $h_\infty(x)=\lim_{r\to\infty}h_r(x)$ exists. The origin is an asymptotically stable equilibrium of $\dot x=h_\infty(x)$: it is Lyapunov stable and all solutions starting sufficiently near it tend to it.

**Noise (A2).** Use the filtration $\mathcal F_n=\sigma(X_0,\ldots,X_n,M_1,\ldots,M_n)$, with $\mathcal F_0=\sigma(X_0)$. The noise terms are integrable martingale differences. For some finite $C_0\ge 0$, for every initial state and each $n\ge 0$, almost surely

$$
\mathbb E[M_{n+1}\mid\mathcal F_n]=0,\qquad
\mathbb E[\|M_{n+1}\|^2\mid\mathcal F_n]\le C_0(1+\|X_n\|^2).
$$

**Step conditions.** The tapering condition (TS) is

$$
0<a_n\le 1\quad(n\ge 0),\qquad \sum_{n\ge 0}a_n=\infty,\qquad \sum_{n\ge 0}a_n^2<\infty.
$$

The alternative bounded step condition (BS) requires constants $0<\alpha_-<\alpha_+<1$ with $\alpha_-\le a_n\le\alpha_+$ for every $n\ge 0$.

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Natural filtration of a family of functions](../../../../../../Probability/stochastic-processes/filtrations/filtration-natural.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Is Stable](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-stable.md)
- [Local asymptotic stability of the origin for a vector field](../../../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stable.md)
- [Forward solution of an autonomous ODE](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md)
- [Almost everywhere](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

None.

## Sources

- V. S. Borkar and S. P. Meyn, [*The O.D.E. Method for Convergence of Stochastic Approximation and Reinforcement Learning*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf), SIAM Journal on Control and Optimization 38(2) (2000), 447-469, equations (1.1)-(1.5), pp. 447-448, for the recursion and scaled fields; §2, p. 449, for (A1), (A2), (TS) and (BS).

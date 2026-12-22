# Almost sure convergence to the equilibrium of the mean ODE

Let $(X_n)_{n\ge 0}$ follow the synchronous Borkar-Meyn recursion under (A1), (A2) and (TS). In addition to the stability assumption on the limiting field $h_\infty$, suppose the unscaled equation

$$
\dot x=h(x)
$$

has a unique globally asymptotically stable equilibrium $x^*\in\mathbb R^d$. That is, $x^*$ is Lyapunov stable and attracts solutions from every initial state in $\mathbb R^d$. Then for every $X_0\in\mathbb R^d$,

$$
X_n\longrightarrow x^*\quad\text{almost surely as }n\to\infty.
$$

## Depends on

- [Borkar-Meyn hypotheses for synchronous stochastic approximation](borkar-meyn-hypotheses.md)
- [Is Globally Asymptotically Stable](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-globally-asymptotically-stable.md)
- [Forward solution of an autonomous ODE](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md)
- [Is Stable](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-stable.md)
- [Almost everywhere](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Borkar-Meyn stability with tapering steps](borkar-meyn-stability.md)
- [Block rescaling of stochastic approximation](block-rescaling-of-stochastic-approximation.md)
- [Almost sure tracking of the rescaled ODE](tracking-of-the-rescaled-ode.md), for the limit (2.1) of the unscaled interpolation.
- [Continuous dependence on initial data](../../../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-locally-lipsc.md), for a time $T$ that serves every initial point of a bounded set in step (ii) of the proof.

## Sources

- V. S. Borkar and S. P. Meyn, [*The O.D.E. Method for Convergence of Stochastic Approximation and Reinforcement Learning*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf), SIAM Journal on Control and Optimization 38(2) (2000), 447-469, Theorem 2.2 and its proof, pp. 450-451, including (2.1); (1.2), p. 447, for the mean ODE; proof of Lemma 4.6, pp. 463-464, for the comparison argument.

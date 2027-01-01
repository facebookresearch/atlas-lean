# Borkar-Meyn stability with tapering steps

Let $(X_n)_{n\ge 0}$ satisfy the synchronous Borkar-Meyn recursion with drift condition (A1), noise condition (A2) and tapering steps (TS). For every initial state $X_0\in\mathbb R^d$,

$$
\mathbb P\left(\sup_{n\ge 0}\|X_n\|<\infty\right)=1.
$$

## Depends on

- [Borkar-Meyn hypotheses for synchronous stochastic approximation](borkar-meyn-hypotheses.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Block rescaling of stochastic approximation](block-rescaling-of-stochastic-approximation.md)
- [Uniform decay of the scaled ODEs on a time window](uniform-decay-of-the-scaled-odes.md)
- [Almost sure tracking of the rescaled ODE](tracking-of-the-rescaled-ode.md)

## Sources

- V. S. Borkar and S. P. Meyn, [*The O.D.E. Method for Convergence of Stochastic Approximation and Reinforcement Learning*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf), SIAM Journal on Control and Optimization 38(2) (2000), 447-469, Theorem 2.1(i), p. 450, and its proof including (4.5), p. 464.

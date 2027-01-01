# Unbounded solutions despite decaying linear solutions

For Perron’s triangular system suppose

$$\frac12<\alpha<\frac12+\frac14e^{-\pi}.$$

Every solution of the linearized equation decays exponentially as $t\to\infty$ from a fixed starting time. In contrast, every solution of the full equation with $u(t)=c_1e^{-\alpha t}$ and $c_1\ne0$ is unbounded as $t\to\infty$, regardless of the constant $c_2$ in its [second coordinate](solution-of-perrons-quadratically-forced-system.md).

Thus exponential decay of each linearized solution cannot replace the hypothesis $\|\Pi(t,s)\|\le C e^{-a(t-s)}$ with the same $C,a>0$ for every $t\ge s$ in [the perturbation theorem](../../../contractive-solutions/exponential-decay-under-a-locally-linearly-bounded-nonlinearity.md). Here $\Pi(t,s)$ sends linear data at $s$ to their value at $t$, and its norm is the operator norm for the Euclidean vector norm.

## Depends on

- [Perron’s triangular system](perrons-triangular-system.md)
- [Solution of Perron’s quadratically forced system](solution-of-perrons-quadratically-forced-system.md): the constants $c_1$ and $c_2$.
- [Exponential decay under a locally linearly bounded nonlinear perturbation](../../../contractive-solutions/exponential-decay-under-a-locally-linearly-bounded-nonlinearity.md): the theorem whose uniform two-time hypothesis is discussed.
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Linear propagator and decay from a fixed time](linear-propagator-and-decay-from-a-fixed-time.md)
- [Solution of Perron’s quadratically forced system](solution-of-perrons-quadratically-forced-system.md)
- [Sine is strictly increasing on its principal half-period](../../../../special-functions/elementary-transcendental-functions/principal-real-arcsine/sine-is-strictly-increasing-on-its-principal-half-period.md)
- [Monotonicity of a nonnegative integral under almost inclusion](../../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/set-integral-comparison-under-almost-inclusion.md)
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Growth of the real exponential at positive infinity](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/tendsto-exp-at-top.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=113), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §3.7, p. 102, conclusion of the Perron example, with the sufficient two-time hypothesis (3.166) of Theorem 3.26, p. 101.

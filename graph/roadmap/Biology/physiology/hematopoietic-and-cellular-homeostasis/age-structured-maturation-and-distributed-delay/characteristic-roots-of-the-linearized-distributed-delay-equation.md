# Characteristic roots of the linearized distributed delay equation

Let $K_A$ be a probability density on $[0, \infty)$. Its Laplace transform
$\mathcal L[K_A](s) = \int_0^\infty e^{-s\varphi} K_A(\varphi)\,d\varphi$ is defined on the domain
$D = \{s\in\mathbb C : \int_0^\infty e^{-\operatorname{Re}(s)\varphi}K_A(\varphi)\,d\varphi < \infty\}$ of absolute convergence.
For the one-sided transform, use the complex-valued zero extension of $K_A$ to $\mathbb R$.
Let $\beta > 0$, $V_a^* > 0$, $\mu^* \ge 0$ and $k_1, k_2, \gamma^* \in \mathbb R$ be constants
($\mu^* \ge 0$ is an explicit restriction).
Consider the following characteristic equation, with the coefficients left arbitrary as above and with a root meaning
$\lambda\in\mathbb C$ such that $(\mu^*+\lambda)/V_a^*\in D$ and

$$\lambda - (k_1 - \gamma^*) - k_2 \frac{\beta}{V_a^*} \mathcal L[K_A]\bigl((\mu^* + \lambda)/V_a^*\bigr) = 0.$$

Then:

1. if $|k_2| \frac{\beta}{V_a^*} \mathcal L[K_A](\mu^*/V_a^*) < \gamma^* - k_1$, every root $\lambda$ has $\operatorname{Re}\lambda < 0$;
2. if $k_2 \frac{\beta}{V_a^*} \mathcal L[K_A](\mu^*/V_a^*) > \gamma^* - k_1$, there is a real root $\lambda > 0$.

## Proof

For $\operatorname{Re} s \ge 0$, $|\mathcal L[K_A](s)| \le \mathcal L[K_A](\operatorname{Re} s) \le \mathcal L[K_A](0) = 1$, and
$\mathcal L[K_A]$ is nonincreasing on $[0, \infty)$. If a root had $\operatorname{Re}\lambda \ge 0$, taking real parts gives
$\operatorname{Re}\lambda \le (k_1 - \gamma^*) + |k_2| \frac{\beta}{V_a^*} \mathcal L[K_A]\bigl((\mu^* + \operatorname{Re}\lambda)/V_a^*\bigr) \le (k_1 - \gamma^*) + |k_2| \frac{\beta}{V_a^*} \mathcal L[K_A](\mu^*/V_a^*) < 0$
under the hypothesis of part 1, a contradiction. For part 2, the real function
$g(\lambda) = k_1 - \gamma^* - \lambda + k_2 \frac{\beta}{V_a^*} \mathcal L[K_A]\bigl((\lambda + \mu^*)/V_a^*\bigr)$ is continuous on
$[0, \infty)$, positive at $0$ by hypothesis, and tends to $-\infty$ because the Laplace term is bounded, so it vanishes
at some $\lambda > 0$.

## Context

The source's Proposition 3.2 proves these root-location conclusions for Eq. (3.7), its characteristic equation for the
linearized [state-dependent distributed delay equation](mckendrick-maturation-model-with-variable-ageing-rate.md).
Here $\gamma^*$ is the real coefficient appearing in that characteristic equation;
no identification with a derivative of the nonlinear clearance term is asserted.

## Expansion

Statement prerequisites:

- [The one-sided Laplace transform](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md), evaluated only on the domain $D$ above
- [Convergence of the Laplace transform](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent.md), for its domain of absolute convergence

Proof prerequisites:

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), applied to the real characteristic function with reversed sign if necessary
- [Dominated convergence for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md), for continuity of the real Laplace term
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)

## Sources

- T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models and state dependent distributed delay differential equations", *Mathematical Biosciences and Engineering* 16(5) (2019), 5419–5450, <https://doi.org/10.3934/mbe.2019270>; published version, Section 3.1: the equilibrium relation (3.4), the linearization (3.5)–(3.6), the characteristic equation (3.7) and Proposition 3.2 with its proof (pages 5426–5429).

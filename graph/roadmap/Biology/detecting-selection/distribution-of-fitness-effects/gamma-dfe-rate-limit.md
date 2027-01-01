# Gamma-DFE power law for the F-based substitution rate

Fix a mutation rate $u>0$ and a [gamma DFE](gamma-dfe.md) of shape $a>0$ and rate $r>0$,
independent of the effective population size $N>0$. For a selection coefficient $s$ drawn
from this law, $k_N/u$ is the mean of $F(4Ns)$, where $F(0)=1$ and $F(-y)=y/(e^y-1)$
for $y>0$.

With $q=r/(4N)$ the [Hurwitz zeta factor](gamma-dfe-rate-factor.md) is the normalized
rate $k_N/(u a q^a)=\zeta(1+a,1+q)$. Its leading term for $q\downarrow 0$ is the
Riemann zeta value $\zeta(1+a)$. Equivalently, in population-size notation,

$$
\lim_{N\to\infty}N^a\frac{k_N}{u}=a\,\zeta(1+a)\left(\frac r4\right)^a.
$$

The limit varies $N$, not the shape $a$. It concerns the specified rate model, not a
uniform approximation to finite-population fixation probabilities.

## Depends on

- [Gamma distribution of fitness effects](gamma-dfe.md)
- [F-based deleterious rate model](nearly-neutral-theory-substitution-rate-decrease.md)
- [Real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Hurwitz zeta factor in the gamma-DFE rate](gamma-dfe-rate-factor.md): this identifies the normalization.
- [Bose–Einstein integral with an exponential weight](../../../NumberTheory/zeta-l-functions/riemann-zeta/bose-einstein-integral.md): the same integral at $q=0$ gives the finite limiting value.
- [Nonvanishing of the gamma function away from its poles](../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md): the factor $\Gamma(1+a)$ is nonzero.
- [Monotone convergence for nonnegative functions](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): for $y>0$, the weights $e^{-qy}$ increase to one along $q=1/n$, $n\ge 1$.
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): bound the integral for intermediate real $q$ between its values at $1/(n+1)$ and $1/n$.

## Sources

- T. M. Apostol, *Zeta and Related Functions*, NIST Digital Library of Mathematical Functions, version 1.2.9 (2026-12-15), [25.11.41](https://dlmf.nist.gov/25.11#E41): the constant term of the small-shift expansion of $\zeta(s,1+q)$ for fixed $s=1+a$.
- J. J. Welch, A. Eyre-Walker and D. Waxman, [*Divergence and Polymorphism Under the Nearly Neutral Theory of Molecular Evolution*](https://www.dwaxman.com/Papers/NN.pdf#page=3), Journal of Molecular Evolution 67 (2008), pp. 420–421. Equation (17) gives the exact normalized factor with $\beta=a$ and $\beta/|\bar\gamma|=q$. Equations (23) and (25) give the leading rate as an approximation and its population-size dependence, not a limit theorem.

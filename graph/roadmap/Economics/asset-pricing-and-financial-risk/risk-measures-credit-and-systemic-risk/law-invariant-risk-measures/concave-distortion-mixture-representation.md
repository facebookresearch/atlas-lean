# Mixture representation of concave distortion functions

A **concave distortion function** is a concave, nondecreasing function $\psi\colon[0,1]\to[0,1]$ with $\psi(0)=0$ and $\psi(1)=1$.

**Theorem.** Every concave distortion function $\psi$ admits a unique Borel probability measure $\mu$ on $[0,1]$ such that

$$
\psi(s) = \mu(\lbrace 0\rbrace)\,\mathbf{1}_{(0,1]}(s) + \int_{(0,1]} \min\!\left(\frac{s}{\lambda}, 1\right)\,\mu(d\lambda), \qquad s \in [0,1].
$$

## Proof depends on

- [Carathéodory extension theorem](../../../../MeasureTheory/measures/carath-odory-s-extension-theorem/caratheodory-extension-theorem.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Proof route

Set $\mu(\lbrace 0\rbrace) = \lim_{s\downarrow 0}\psi(s)$. On $(0,1]$, $\psi$ is concave, continuous and nondecreasing, so its right derivative $\psi'_+$ is nonnegative, right-continuous and nonincreasing. Constructing the Borel measure of $-\psi'_+$ via the [Carathéodory extension theorem](../../../../MeasureTheory/measures/carath-odory-s-extension-theorem/caratheodory-extension-theorem.md) and weighting it by $\lambda$ (with an atom of mass $\psi'_+(1-)$ at $1$) yields a Borel probability measure $\mu$ on $[0,1]$ satisfying $\psi'_+(s) = \int_{(s,1]} \lambda^{-1}\,\mu(d\lambda)$ for $s\in(0,1)$. Applying [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) then recovers $\psi(s) - \psi(0+) = \int_0^s \psi'_+(t)\,dt = \int_{(0,1]} \min(s/\lambda, 1)\,\mu(d\lambda)$.

## Sources

- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 3rd revised and extended ed., de Gruyter, 2011, Section 4.6 (Concave distortions, pp. 219–227).

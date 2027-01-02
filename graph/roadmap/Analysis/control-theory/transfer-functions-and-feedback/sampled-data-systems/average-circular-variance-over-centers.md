# Averaging the mean squared circular distance of a probability measure on the circle over all centers gives $\pi^2/3$

For a Borel probability measure $\mu$ on $\mathbb T=\mathbb R/2\pi\mathbb Z$ and $c\in\mathbb R$ write $d(\theta,c)=\min_{k\in\mathbb Z}|\theta-c+2\pi k|$, for any representative of $\theta$, and $\Phi_\mu(c)=\int d(\theta,c)^2\,d\mu(\theta)$. The function $\Phi_\mu$ is continuous and $2\pi$-periodic, so it attains its minimum $m(\mu)=\min_c\Phi_\mu(c)$.

**Lemma.**

$$
\frac1{2\pi}\int_0^{2\pi}\Phi_\mu(c)\,dc=\frac{\pi^2}3,\qquad\text{hence}\qquad m(\mu)\le\frac{\pi^2}3 .
$$

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md), for the minimum $m(\mu)$ of the continuous periodic function $\Phi_\mu$ on $[0,2\pi]$; continuity follows from $|d(\theta,c)^2-d(\theta,c')^2|\le2\pi|c-c'|$.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the jointly continuous bounded function $(\theta,c)\mapsto d(\theta,c)^2$ on $\mathbb T\times[0,2\pi]$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for $\frac1{2\pi}\int_{-\pi}^{\pi}u^2\,du=\frac{\pi^2}3$; by periodicity this is $\frac1{2\pi}\int_0^{2\pi}d(\theta,c)^2\,dc$ for every $\theta$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.

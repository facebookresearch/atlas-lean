# Fréchet distribution of efficiencies

Let $0 < \alpha < 1$, $m > 0$ and $\zeta > 0$. Let $\nu$ be the measure on $(0, \infty)$ with $\nu((z, \infty)) = mz^{-\zeta}$ for every $z > 0$: under Assumption 2 of the source, it is the intensity of upstream techniques by productivity. For a distribution function $F$ on $[0, \infty)$, consider the fixed-point equation

$$F(q) = \exp\Bigl(-\int_0^\infty\bigl[1 - F\bigl((q/z)^{1/\alpha}\bigr)\bigr]\,\nu(dz)\Bigr), \qquad q > 0.$$

**Theorem.** For $\theta > 0$, the Fréchet distribution $F_\theta(q) = e^{-\theta q^{-\zeta}}$ solves this equation if and only if

$$\theta = \bigl(m\,\Gamma(1-\alpha)\bigr)^{1/(1-\alpha)}.$$

**Proof.** Fix $q > 0$. With $F = F_\theta$, the integrand is $1 - \exp(-\theta q^{-\zeta/\alpha}z^{\zeta/\alpha})$, and $\nu(dz) = m\zeta z^{-\zeta-1}dz$. Substitute $u = \theta q^{-\zeta/\alpha}z^{\zeta/\alpha}$. Then $z^{-\zeta} = \theta^{\alpha}q^{-\zeta}u^{-\alpha}$, so $\nu(dz)$ corresponds to $m\theta^{\alpha}q^{-\zeta}\cdot\alpha u^{-\alpha-1}du$. The integral becomes

$$m\theta^{\alpha}q^{-\zeta}\int_0^\infty(1 - e^{-u})\,\alpha u^{-\alpha-1}\,du = m\theta^{\alpha}q^{-\zeta}\int_0^\infty u^{-\alpha}e^{-u}\,du = m\theta^{\alpha}\Gamma(1-\alpha)\,q^{-\zeta}.$$

The middle step integrates by parts. The boundary term $-(1 - e^{-u})u^{-\alpha}$ vanishes at $0$, where it behaves like $u^{1-\alpha}$, and at $\infty$, since $\alpha > 0$; and $\Gamma(1-\alpha)$ is finite because $1 - \alpha > 0$.

So the right side of the equation is $\exp(-m\Gamma(1-\alpha)\theta^{\alpha}q^{-\zeta})$. It equals $e^{-\theta q^{-\zeta}}$ for all $q > 0$ if and only if $\theta = m\Gamma(1-\alpha)\theta^{\alpha}$. For $\theta > 0$ this means $\theta^{1-\alpha} = m\Gamma(1-\alpha)$. ∎

The source states that under Assumption 2 every solution of its equation (12) is Fréchet. This page proves which Fréchet distributions solve it.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 3, Assumption 2 and the Fréchet solution of equation (12). Pages 575–576.

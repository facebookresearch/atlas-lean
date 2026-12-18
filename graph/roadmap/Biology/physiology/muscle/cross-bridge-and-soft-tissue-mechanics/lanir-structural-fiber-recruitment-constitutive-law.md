# Lanir structural fibre-recruitment constitutive law

In Lanir's structural model with fibres aligned to the load, collagen fibres bear load only after straightening; the nominal stress is an integral over recruited fibres whose second derivative is $ED(\lambda)/\lambda$, so the toe region is convex and the recruitment density is recoverable.

Consider the special case of Lanir's structural model in which all fibres are aligned with a uniaxial load at stretch $\lambda\ge1$, deform affinely, carry no load until straightening at their own stretch $x\ge1$, and are then linear elastic in the strain $\lambda/x-1$; matrix and interfibre interactions are neglected. Let the straightening stretches have a continuous probability density $D$ on $[1,\infty)$, let $E>0$ be the fibre modulus times the fibre area fraction, and let $\sigma(\lambda)$ be the nominal (first Piola-Kirchhoff) stress along the fibres,

$$
\sigma(\lambda)=E\int_1^\lambda D(x)\Bigl(\frac\lambda x-1\Bigr)dx .
$$

**Theorem (Lanir, 1983).** Under the hypotheses above $\sigma$ is twice continuously differentiable on $(1,\infty)$ with

$$
\sigma'(\lambda)=E\int_1^\lambda\frac{D(x)}{x}\,dx,\qquad \sigma''(\lambda)=\frac{E\,D(\lambda)}{\lambda}\ge0 ,
$$

so $\sigma$ is nondecreasing and convex, and $D(\lambda)=\lambda\sigma''(\lambda)/E$.

## Depends on

- [Strain invariants of a fibre-reinforced solid](../mathematical-biomechanics/fibre-reinforced-hyperelasticity/strain-invariants-of-a-fibre-reinforced-solid.md)

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lanir's structural model specialized to fibres aligned with the load, linear elastic once straightened, with a density of straightening stretches
2. Nominal stress as an integral over recruited fibres and its first two derivatives
3. Convexity of the toe region and recovery of the recruitment density from the stress-stretch curve

## Sources

- [Y. Lanir, *Constitutive equations for fibrous connective tissues*, J. Biomech. 16 (1983), 1-12](https://doi.org/10.1016/0021-9290(83)90041-6)

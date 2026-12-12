# Fung's exponential pseudoelasticity law for soft tissues

Fung observed that soft-tissue stiffness grows linearly with stress, which forces an exponential loading curve; the multiaxial generalization $W=\frac c2(e^Q-1)$ with $Q$ quadratic in Green strain is convex whenever $Q$ is positive definite.

Let a preconditioned soft tissue be loaded uniaxially with Lagrangian stress $T(\lambda)$ a $C^1$ function of the stretch $\lambda$ on an interval containing $\lambda^*$, with $T(\lambda^*)=T^*$, and suppose that $dT/d\lambda=\alpha\,(T+\beta)$ for constants $\alpha>0$, $\beta>0$. For the multiaxial law, let $\mathbf{E}$ be the Green-Lagrange strain, $Q(\mathbf{E})=a_{ijkl}E_{ij}E_{kl}$ a quadratic form with symmetric coefficients, $c>0$, and $W(\mathbf{E})=\frac c2\bigl(e^{Q(\mathbf E)}-1\bigr)$.

**Theorem (Fung, 1967; Fung, Fronek and Patitucci, 1979).** Under the hypotheses above the loading curve is

$$
T(\lambda)=(T^*+\beta)\,e^{\alpha(\lambda-\lambda^*)}-\beta ,
$$

and if $Q$ is positive definite on symmetric tensors then $W$ is a strictly convex function of $\mathbf{E}$ with $W(\mathbf 0)=0$ and $W(\mathbf E)>0$ for $\mathbf E\ne\mathbf 0$.

## Depends on

None.

## Proof depends on

- [Strain invariants of a fibre-reinforced solid](../mathematical-biomechanics/fibre-reinforced-hyperelasticity/strain-invariants-of-a-fibre-reinforced-solid.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Uniaxial stiffness-stress relation as a linear ordinary differential equation and its exponential solution
2. Multiaxial pseudo-strain-energy with a quadratic form in the Green strain
3. Convexity of the exponential strain energy under positive definiteness of the quadratic form

## Sources

- [Y. C. Fung, *Elasticity of soft tissues in simple elongation*, Am. J. Physiol. 213 (1967), 1532-1544](https://doi.org/10.1152/ajplegacy.1967.213.6.1532)
- [Y. C. Fung, K. Fronek and P. Patitucci, *Pseudoelasticity of arteries and the choice of its mathematical expression*, Am. J. Physiol. 237 (1979), H620-H631](https://doi.org/10.1152/ajpheart.1979.237.5.H620)

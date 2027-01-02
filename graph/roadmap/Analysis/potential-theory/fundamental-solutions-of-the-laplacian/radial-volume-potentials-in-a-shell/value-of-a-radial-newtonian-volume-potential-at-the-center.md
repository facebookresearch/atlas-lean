# Value of a radial Newtonian volume potential at the center

**Lemma (Ivrii, §7.3.1, equation (7.3.1), p. 258, before restricting the radial integral).** Let $n\ge 3$, let $F$ be a real-valued density profile on $[0,\infty)$, and let $U$ be the Newtonian volume potential of the density $y\mapsto F(|y|)$ on $\mathbb R^n$. Use the kernel $-|x-y|^{2-n}/((n-2)\sigma_n)$, where $\sigma_n$ is the surface area of the unit sphere in $\mathbb R^n$. If the volume integral defining $U$ is finite at the origin, then

$$
U(0)=-\frac{1}{n-2}\int_0^\infty sF(s)\,ds.
$$

At the origin the kernel depends only on the source radius $s=|y|$. In polar coordinates, integration over the sphere contributes the factor $\sigma_n s^{n-1}$. The factor $\sigma_n$ cancels the kernel normalization, and $s^{2-n}s^{n-1}=s$ gives the radial weight.

## Depends on

- [Newtonian volume potential of a radial source](newtonian-volume-potential-of-a-radial-source.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=268), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §7.3.1, equation (7.3.1) and the explanation of its lower limit, p. 258; §7.3.2, equation (7.2.8), p. 260, for the kernel normalization; §7.2.4, proof of Theorem 7.2.4(ii), p. 257, for the polar volume factor.

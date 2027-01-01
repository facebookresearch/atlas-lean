# Uniform comparison of complex powers with real powers in a Delta domain

Fix $R>1$ and $0<\phi<\pi/2$, and let $\Delta=\{z\in\mathbb C:|z|<R,\ z\ne1,\ |\arg(z-1)|>\phi\}$ be the [Delta domain](delta-domain.md) at $1$, with the principal argument. For $z\in\Delta$ the number $1-z$ is not a nonpositive real, and for complex $a$ put $(1-z)^{-a}=\exp(-a\operatorname{Log}(1-z))$ with the principal logarithm.

For every $A\ge0$ there is a constant $\lambda\ge1$, depending only on $A$, such that for every complex $a$ with $|a|\le A$ and every $z\in\Delta$,

$$|(1-z)^{-a}|\le\lambda\,|1-z|^{-\operatorname{Re}a}.$$

The bound is uniform in $a$; the real power on the right has the real part of $a$ as its exponent.

## Depends on

- [Delta domains](delta-domain.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, proof of Lemma IX.2, (54)–(55), p. 668](https://ac.cs.princeton.edu/home/AC.pdf): writing $\alpha(u)=\sigma(u)+i\tau(u)$ with $|\tau(u)|\le A$, the factor coming from the imaginary part stays bounded by a computable constant on the transfer contour because the argument of $1-z$ stays in a bounded range. The source states the bound for $z$ on the transfer contour; the same argument applies on all of $\Delta$, where $|\operatorname{Im}\operatorname{Log}(1-z)|<\pi$.

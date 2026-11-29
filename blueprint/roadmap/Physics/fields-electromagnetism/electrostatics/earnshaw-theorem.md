# Earnshaw's theorem: no stable electrostatic equilibrium in a charge-free region

In a region without charge the electrostatic potential is harmonic, so it has no strict local minimum or maximum there; a test charge therefore has no position of stable equilibrium in such a region.

Let $U \subseteq \mathbb R^3$ be open and let $\phi \in C^2(U)$ be harmonic on $U$, $\Delta \phi = 0$. (This is the electrostatic potential where the charge density vanishes: $E = -\nabla\phi$ and $\nabla \cdot E = \rho/\epsilon_0 = 0$.) Then no point $x_0 \in U$ is a strict local minimum of $\phi$, and no point is a strict local maximum. Consequently, for every charge $q \ne 0$ the potential energy $q\phi$ of a test charge has no strict local minimum in $U$.

Strictness matters: a constant potential has every point as a non-strict minimum. The theorem says nothing at a point carrying charge, where $\phi$ is not harmonic.

## Depends on

None.

## Proof depends on

- [Mean-value property of harmonic functions, and its converse](../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md)

## Expansion

Suppose $x_0$ were a strict local minimum: there is $r > 0$ with $\overline B(x_0, r) \subseteq U$ and $\phi(y) > \phi(x_0)$ for $0 < |y - x_0| \le r$. The ball average of $\phi$ over $\overline B(x_0, r)$ is then strictly larger than $\phi(x_0)$ (the integrand exceeds $\phi(x_0)$ off a null set and is continuous), contradicting the mean-value property. Apply the same argument to $-\phi$ for maxima. The source argues with Gauss's law: at a stable point the field would point inward on a small sphere, giving negative flux without enclosed charge.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 5-2; free online edition, California Institute of Technology, [Chapter 5](https://www.feynmanlectures.caltech.edu/II_05.html).

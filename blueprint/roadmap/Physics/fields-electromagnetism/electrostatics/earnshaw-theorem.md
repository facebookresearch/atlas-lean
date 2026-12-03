# Earnshaw's theorem: no stable electrostatic equilibrium in a charge-free region

Earnshaw's theorem, as Feynman, Leighton and Sands state it (Volume II, Section 5-2), says that a test charge has no position of stable equilibrium in a region without charge. In such a region the electrostatic potential is harmonic, and the theorem takes this form: it has no strict local minimum or maximum there.

Let $U \subseteq \mathbb R^3$ be open, with the Euclidean structure, and let $\phi$ be harmonic on $U$: $\phi$ is $C^2$ and $\Delta \phi = 0$ near each point of $U$. (This is the electrostatic potential where the charge density vanishes: $E = -\nabla\phi$ and $\nabla \cdot E = \rho/\epsilon_0 = 0$.) Then no point $x_0 \in U$ is a strict local minimum of $\phi$, and no point is a strict local maximum, where $x_0$ is a strict local minimum when $\phi(x_0) < \phi(x)$ for all $x \ne x_0$ near $x_0$. Consequently, for every charge $q \ne 0$ the potential energy $q\phi$ of a test charge has no strict local minimum in $U$.

## Remarks

Feynman, Leighton and Sands (Section 5-2) state that there are no points of stable equilibrium in any electrostatic field, except right on top of another charge, and see why using Gauss's law: at a position of stable equilibrium for a charge the field at all nearby points would point toward it, which violates Gauss's law if there is no charge there. Strictness matters: a constant potential has every point as a non-strict minimum. The theorem says nothing at a point carrying charge, where $\phi$ is not harmonic.

## Expansion

A proof by the mean-value property, not the source's. Suppose $x_0$ were a strict local minimum: there is $r > 0$ with $\overline B(x_0, r) \subseteq U$ and $\phi(y) > \phi(x_0)$ for $0 < |y - x_0| \le r$. The ball average of $\phi$ over $\overline B(x_0, r)$ is then strictly larger than $\phi(x_0)$ (the integrand exceeds $\phi(x_0)$ off a null set and is continuous), contradicting the [mean-value property](../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md). Apply the same argument to $-\phi$ for maxima. The source argues with Gauss's law: at a stable point the field would point inward on a small sphere, giving negative flux without enclosed charge.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 5-2; free online edition, California Institute of Technology, [Chapter 5](https://www.feynmanlectures.caltech.edu/II_05.html).

# Laue condition is equivalent to Bragg's law

For elastic scattering by a crystal, the change of wavevector is a reciprocal-lattice vector exactly when it is normal to a family of lattice planes and the glancing angle satisfies Bragg's law $2d\sin\theta = n\lambda$ for that family's spacing $d$ and a positive integer $n$.

Let $\Lambda$ be a Bravais lattice in $\mathbb R^3$ with crystallographic reciprocal vectors $G_h$ and [interplanar spacings](../../../Geometry/discrete-geometry/part-02/metric-tensors-miller-indices-and-interplanar-sp/interplanar-spacing.md) $d_h = 1/\lVert G_h\rVert$; its physics-convention reciprocal lattice consists of the vectors [$2\pi G_h$](../../../Geometry/discrete-geometry/part-02/metric-tensors-miller-indices-and-interplanar-sp/reciprocal-vector-eq-phys-smul.md), $h \in \mathbb Z^3$. Let $\lambda > 0$ and let $\mathbf k, \mathbf k' \in \mathbb R^3$ be incident and scattered wavevectors with $\lVert\mathbf k\rVert = \lVert\mathbf k'\rVert = 2\pi/\lambda$ (elastic scattering) and $\mathbf k' \ne \mathbf k$. Let $2\theta \in (0, \pi]$ be the angle between $\mathbf k$ and $\mathbf k'$, so $\theta$ is the glancing angle to the planes normal to $\mathbf k' - \mathbf k$.

**Theorem.** The following are equivalent:

1. (Laue) $\mathbf k' - \mathbf k = 2\pi G_h$ for some $h \in \mathbb Z^3 \setminus \{0\}$;
2. (Bragg) there are a primitive index $h_0 \in \mathbb Z^3$ (components with greatest common divisor $1$) and an integer $n \ge 1$ such that $\mathbf k' - \mathbf k$ is a positive multiple of $G_{h_0}$ and $2d_{h_0}\sin\theta = n\lambda$.

When they hold, $h = nh_0$, and $G_{h_0}$ bisects the angle between $-\mathbf k$ and $\mathbf k'$, so $\mathbf k'$ is the mirror image of $\mathbf k$ in the planes normal to $G_{h_0}$.

The integer $n$ is the order of the reflection; $d_{nh_0} = d_{h_0}/n$, so an $n$-th order reflection from the planes $h_0$ is the first-order reflection of the index $nh_0$. The equivalence is geometric and does not decide intensities.

## Expansion

For two vectors of equal length $2\pi/\lambda$ at angle $2\theta$, $\lVert\mathbf k' - \mathbf k\rVert = (4\pi/\lambda)\sin\theta$, and $\mathbf k' - \mathbf k = \mathbf k' + (-\mathbf k)$, a sum of two vectors of equal length, bisects their angle. Every nonzero $h$ is $nh_0$ with $n = \gcd$ of its components and $h_0$ primitive, and $G_h = nG_{h_0}$ by linearity. Then $\mathbf k' - \mathbf k = 2\pi nG_{h_0}$ holds exactly when the directions agree and the lengths agree, $(4\pi/\lambda)\sin\theta = 2\pi n/d_{h_0}$, which is Bragg's law.

Statement prerequisites:

- [Interplanar spacing](../../../Geometry/discrete-geometry/part-02/metric-tensors-miller-indices-and-interplanar-sp/interplanar-spacing.md)
- [Crystallographic and physical reciprocal vectors](../../../Geometry/discrete-geometry/part-02/metric-tensors-miller-indices-and-interplanar-sp/reciprocal-vector-eq-phys-smul.md)

Proof prerequisites:

- [Interplanar spacing](../../../Geometry/discrete-geometry/part-02/metric-tensors-miller-indices-and-interplanar-sp/interplanar-spacing.md)
- [Crystallographic and physical reciprocal vectors](../../../Geometry/discrete-geometry/part-02/metric-tensors-miller-indices-and-interplanar-sp/reciprocal-vector-eq-phys-smul.md)

## Sources

- W. H. Bragg and W. L. Bragg, *The reflection of X-rays by crystals*, Proceedings of the Royal Society of London A 88(605), 428–438 (1913), [doi:10.1098/rspa.1913.0040](https://doi.org/10.1098/rspa.1913.0040).
- TU Delft, *Open Solid State Notes*, chapter "X-ray diffraction", sections "The Laue condition" and the derivation of Bragg's law, [course notes](https://solidstate.quantumtinkerer.tudelft.nl/10_xray/).
- University of Oxford, Department of Physics, Physics Practical Course, *Lab Scripts* listing, [practical course page](https://www-teaching.physics.ox.ac.uk/practical_course/scripts/): SS16, X-ray diffraction.

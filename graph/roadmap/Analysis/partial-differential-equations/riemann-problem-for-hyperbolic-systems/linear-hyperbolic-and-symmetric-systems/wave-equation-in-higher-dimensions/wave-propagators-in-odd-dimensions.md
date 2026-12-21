# Spherical mean formulas for wave propagators in odd dimensions

Let $n=2k+1$ for an integer $k\ge1$, write $a_n$ for the area of the unit sphere in $\mathbb R^n$, and put $c_n=\sqrt{\pi/2}\,a_n/(2\pi)^{n/2}$. For $t\ne0$ let $D=t^{-1}\partial_t$. For $h\in L^2(\mathbb R^n)$ the spherical mean $M_t h$ gives both wave propagators:

$$
\begin{aligned}
 S(t)h &= c_n D^{k-1}\big(t^{2k-1}M_t h\big),\\
 C(t)h &= c_n\,\partial_t D^{k-1}\big(t^{2k-1}M_t h\big).
\end{aligned}
$$

The power $D^0$ means the identity. At $t=0$ the sine propagator is zero and the cosine propagator is the identity.

## Depends on

- [Sine and cosine propagators for the free wave equation](sine-and-cosine-wave-propagators.md)
- [Spherical mean](spherical-mean.md)
- [Unit sphere in Euclidean space](../../../../../Topology/manifolds-geometric-topology/annulus-theorem/sph.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fundamental solution of the heat equation](../../../parabolic-equations/heat-equation/heat-kernel.md)

## Expansion

Attach the Gaussian time average of the cosine propagator, the polar decomposition of the heat integral and the one-sided Laplace transform uniqueness used in Driver, §47.6.1, pp. 984–985.

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=206), UCSD lecture notes, June 9, 2003, §47.6.1, Theorem 47.12 and its derivation, pp. 984–986; (47.3)–(47.4), p. 973 (values at zero).

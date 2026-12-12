# Spherical mean

Write $\sigma$ for surface measure on the unit sphere $S^{n-1}\subset\mathbb R^n$, with $n\ge 2$. For a scalar function $h$, centre $x\in\mathbb R^n$ and parameter $r\in\mathbb R$, its spherical mean is

$$
M_rh(x)=\frac{1}{\sigma(S^{n-1})}\int_{S^{n-1}} h(x+r\omega)\,d\sigma(\omega)
$$

whenever the integrand is integrable. For $r\ne0$ this averages $h$ over the sphere of radius $|r|$ about $x$, with total weight one; $M_0h(x)=h(x)$.

## Depends on

- [Unit sphere in Euclidean space](../../../../../Topology/manifolds-geometric-topology/annulus-theorem/sph.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=199), UCSD lecture notes, June 9, 2003, §47.2, first display, p. 977 (signed parameter), and §47.4, Theorem 47.6, p. 981 (arbitrary dimension and centre).
- B. K. Driver, [*Analysis Tools with Applications*, Part 1](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=231), UCSD lecture notes, June 9, 2003, §9.4, Definition 9.34, p. 217 (surface measure).

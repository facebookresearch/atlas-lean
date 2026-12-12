# Sine and cosine propagators for the free wave equation

For $n\ge1$ and $h\in L^2(\mathbb R^n)$, let $\widehat h$ be its spatial Fourier transform in angular frequency $\xi$ (phase $e^{-ix\cdot\xi}$). The sine and cosine propagators $S(t)$ and $C(t)$ for the unit-speed wave equation at time $t\in\mathbb R$ are defined by

$$
\widehat{S(t)h}(\xi)=\frac{\sin(t|\xi|)}{|\xi|}\widehat h(\xi),\qquad
\widehat{C(t)h}(\xi)=\cos(t|\xi|)\widehat h(\xi).
$$

The sine multiplier has value $t$ at $\xi=0$. In Laplacian notation these operators are $\sin(t\sqrt{-\Delta})/\sqrt{-\Delta}$ and $\cos(t\sqrt{-\Delta})$, respectively.

## Expansion

Statement prerequisites:

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=195), UCSD lecture notes, June 9, 2003, Ch. 47, (47.1)–(47.4), p. 973.
- J. K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=174), UC Davis, June 18, 2014, §5.B.1, Definition 5.64, p. 168 (angular frequency), and §5.B.4, Theorem 5.71, p. 171 (extension to the square-integrable functions).

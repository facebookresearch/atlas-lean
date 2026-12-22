# L² energy estimate and uniqueness for symmetric hyperbolic systems

Symmetry of the spatial coefficient matrices turns the highest-order spatial derivatives in the $L^2$ inner product into an exact divergence, yielding an a priori Gronwall energy estimate and uniqueness.

Let $\partial_t u + \sum_{j=1}^n A^j(x, t) \partial_{x_j} u + B(x, t) u = f$ be a symmetric hyperbolic system on $\mathbb{R}^n \times [0, T]$ with bounded $A^j \in C^1(\mathbb{R}^n \times [0, T]; \mathbb{R}^{m \times m})$, $B \in L^\infty(\mathbb{R}^n \times [0, T]; \mathbb{R}^{m \times m})$, and $f \in L^2(0, T; L^2(\mathbb{R}^n; \mathbb{R}^m))$. Let the spectral operator-norm bounds

$$
M_1 = \Bigl\| \sum_{j=1}^n \partial_{x_j} A^j \Bigr\|_{L^\infty(\mathbb{R}^n \times [0, T])}, \qquad M_0 = \|B\|_{L^\infty(\mathbb{R}^n \times [0, T])}
$$

be finite, and set $\kappa = M_1 + 2 M_0 + 1$. Then every $C^1$ solution $u$ with compact spatial support (or $u \in C^1([0, T]; L^2) \cap C([0, T]; H^1)$) satisfies for all $t \in [0, T]$,

$$
\|u(t)\|_{L^2(\mathbb{R}^n)}^2 \le e^{\kappa t} \Bigl( \|u(0)\|_{L^2(\mathbb{R}^n)}^2 + \int_0^t \|f(s)\|_{L^2(\mathbb{R}^n)}^2\,ds \Bigr).
$$

In particular, smooth compactly supported (and finite-energy) solutions to the Cauchy problem with prescribed $u(\cdot, 0) = g$ are unique. The proof uses symmetry of $A^j$ to rewrite $2 (A^j \partial_{x_j} u) \cdot u = \partial_{x_j}(u \cdot A^j u) - u \cdot (\partial_{x_j} A^j) u$, integrates over $\mathbb{R}^n$ to drop the divergence term, and applies Gronwall's inequality.

## Depends on

- [Friedrichs symmetric hyperbolic first-order system](symmetric-hyperbolic-first-order-system.md)

## Proof depends on

- [Friedrichs symmetric hyperbolic first-order system](symmetric-hyperbolic-first-order-system.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- [K. O. Friedrichs, Symmetric hyperbolic linear differential equations, *Comm. Pure Appl. Math.* 7 (1954), 345–392](https://doi.org/10.1002/cpa.3160070206), Section 3, pp. 354–358.
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.3.2, pp. 422–425.

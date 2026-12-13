# Runge–Krarup harmonic approximation theorem of physical geodesy

Any potential harmonic outside the Earth and regular at infinity can be approximated uniformly, outside any surface enclosing the Earth, by finite sums of exterior solid spherical harmonics centered at a point inside the Earth.

Let $K\subset\mathbb{R}^3$ be compact (the Earth). Let $\Sigma$ be a closed surface disjoint from $K$ that encloses $K$: $\mathbb{R}^3\setminus\Sigma$ has exactly two components, a bounded connected open set $U\supset{K}$ and an unbounded one, and let $F$ be the closure of the unbounded component. Let $\mathbf{c}\in{U}$ (for example the center of a Bjerhammar sphere inside the Earth). Let $V$ be harmonic in $\mathbb{R}^3\setminus{K}$ and regular at infinity, $V(\mathbf{x})=O(|\mathbf{x}|^{-1})$ as $|\mathbf{x}|\to\infty$. Then for every $\epsilon\gt0$ there exist $N$ and real coefficients $c_{nm}$ such that

$$
\sup_{\mathbf{x}\in F}\left|V(\mathbf{x}) - \sum_{n=0}^N\sum_{m=-n}^n c_{nm}\,\frac{Y_{nm}\left(\frac{\mathbf{x}-\mathbf{c}}{|\mathbf{x}-\mathbf{c}|}\right)}{|\mathbf{x}-\mathbf{c}|^{n+1}}\right| \lt \epsilon,
$$

where $Y_{nm}$ are real spherical harmonics of degree $n$. Each approximant is harmonic in $\mathbb{R}^3\setminus\{\mathbf{c}\}$, although the spherical harmonic expansion of $V$ about $\mathbf{c}$ need not converge on or near $K$.

## Depends on

- [Stokes's theorem of physical geodesy and Stokes's integral formula](stokes-theorem-and-geoid-integral-formula.md)

## Proof depends on

None.

## Sources

- T. Krarup, *A Contribution to the Mathematical Foundation of Physical Geodesy*, Meddelelse No. 44, Danish Geodetic Institute, Copenhagen, 1969, pp. 29-90, [DOI:10.1007/3-540-33767-9_4](https://doi.org/10.1007/3-540-33767-9_4).
- C. Runge, Zur Theorie der eindeutigen analytischen Functionen, *Acta Mathematica* 6 (1885), pp. 229-244, [DOI:10.1007/bf02400416](https://doi.org/10.1007/bf02400416).
- J. L. Walsh, The approximation of harmonic functions by harmonic polynomials and by harmonic rational functions, *Bulletin of the American Mathematical Society* 35 (1929), pp. 499-544, [DOI:10.1090/s0002-9904-1929-04753-0](https://doi.org/10.1090/s0002-9904-1929-04753-0).
- H. Moritz, *Advanced Physical Geodesy*, Wichmann, Karlsruhe, 1980.

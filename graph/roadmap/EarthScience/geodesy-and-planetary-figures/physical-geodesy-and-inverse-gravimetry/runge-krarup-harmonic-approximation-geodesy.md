# Runge–Krarup harmonic approximation theorem of physical geodesy

Moritz (1980, Sec. 7, pp. 63-66, and Sec. 8, from p. 67), crediting Runge (1885) and Krarup (1969, p. 54), states that any potential harmonic outside the Earth and regular at infinity can be approximated uniformly, outside any surface enclosing the Earth, by finite sums of exterior solid spherical harmonics centered at a point inside the Earth.

Let $K\subset\mathbb{R}^3$ be compact (the Earth). Let $\Sigma$ be a closed surface disjoint from $K$ that encloses $K$: $\mathbb{R}^3\setminus\Sigma$ has exactly two components, a bounded connected open set $U\supset{K}$ and an unbounded one, and let $F$ be the closure of the unbounded component. Let $\mathbf{c}\in{U}$ (for example the center of a Bjerhammar sphere inside the Earth). Let $V$ be harmonic in $\mathbb{R}^3\setminus{K}$ and regular at infinity, $V(\mathbf{x})=O(|\mathbf{x}|^{-1})$ as $|\mathbf{x}|\to\infty$. Moritz (1980, Secs. 7 and 8) states that then for every $\epsilon\gt0$ there exist $N$ and real coefficients $c_{nm}$ such that

$$
\sup_{\mathbf{x}\in F}\left|V(\mathbf{x}) - \sum_{n=0}^N\sum_{m=-n}^n c_{nm}\,\frac{Y_{nm}\left(\frac{\mathbf{x}-\mathbf{c}}{|\mathbf{x}-\mathbf{c}|}\right)}{|\mathbf{x}-\mathbf{c}|^{n+1}}\right| \lt \epsilon,
$$

where $Y_{nm}$ are real spherical harmonics of degree $n$.

## Expansion

Following Moritz (1980, Secs. 7 and 8), break this node into planned pages for:

- real spherical harmonics $Y_{nm}$ and the exterior solid harmonics $Y_{nm}\bigl((\mathbf{x}-\mathbf{c})/|\mathbf{x}-\mathbf{c}|\bigr)/|\mathbf{x}-\mathbf{c}|^{n+1}$ (statement prerequisite);
- the Kelvin transform about $\mathbf{c}$: it preserves harmonicity, takes a function harmonic outside $K$ and regular at infinity to one harmonic near the compact image of $F$, extended across $\mathbf{c}$, and takes harmonic polynomials to finite sums of exterior solid harmonics (proof prerequisite);
- Runge's approximation theorem for harmonic functions in $\mathbb{R}^3$ (Walsh's theorem): a function harmonic near a compact set with connected complement is a uniform limit on that set of harmonic polynomials (proof prerequisite).

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Moritz, *Advanced Physical Geodesy*, Wichmann, Karlsruhe, 1980, Sec. 7 ("Convergence of Spherical Harmonics II"), pp. 63-66, and Sec. 8 ("Runge's Theorem"), from p. 67 (not read; unverified).
- C. Runge, Zur Theorie der eindeutigen analytischen Functionen, *Acta Mathematica* 6 (1885), pp. 229-244, [DOI:10.1007/bf02400416](https://doi.org/10.1007/bf02400416), credited through H. Moritz, *Advanced Physical Geodesy*, Wichmann, Karlsruhe, 1980, Sec. 8 ("Runge's Theorem"), from p. 67 (not read; unverified).
- T. Krarup, *A Contribution to the Mathematical Foundation of Physical Geodesy*, Meddelelse No. 44, Danish Geodetic Institute, Copenhagen, 1969, p. 54, as cited in H. Moritz, *Advanced Physical Geodesy*, Wichmann, Karlsruhe, 1980, Sec. 7, p. 65 (not read; unverified).

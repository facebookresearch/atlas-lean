# Two-layer Rainbow public map and its secret subspace flag

Let $\mathbb F_q$ be a finite field and let $v_1,o_1,o_2\ge 1$, $n=v_1+o_1+o_2$, $m=o_1+o_2$. A homogeneous two-layer *Rainbow* public map is $\mathcal P=S\circ\mathcal F\circ T:\mathbb F_q^n\to\mathbb F_q^m$, with $S\in\mathrm{GL}_m(\mathbb F_q)$, $T\in\mathrm{GL}_n(\mathbb F_q)$ and a central map $\mathcal F$ whose first $o_1$ homogeneous quadratic polynomials are Oil-and-Vinegar in $(v_1,o_1)$ variables, so they do not involve the last $o_2$ variables, and whose last $o_2$ polynomials are Oil-and-Vinegar in $(v_1+o_1,o_2)$ variables.

Such a map determines secret subspaces $\mathcal O_2\subset\mathcal O_1\subset\mathbb F_q^n$ with $\dim\mathcal O_2=o_2$ and $\dim\mathcal O_1=o_1+o_2$, namely the images under $T^{-1}$ of the coordinate subspaces of the last $o_2$ and the last $o_1+o_2$ coordinates, and an $o_2$-dimensional subspace $W\subset\mathbb F_q^m$, the image under $S$ of the coordinate subspace of the last $o_2$ components, such that

$$
\mathcal P(\mathcal O_2)=\{0\},\qquad \mathcal P(\mathcal O_1)\subseteq W .
$$

## Depends on

- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Polar differential matrix of a quadratic map](polar-differential-matrix-of-quadratic-map.md)

## Proof depends on

None.

## Expansion

A good expansion checks the definition against Section 2 of Ding and Schmidt and Section 5.1 of Beullens (2021) cited below, in particular the order of the layers and the homogeneous form of the central map, and gives a page to the two properties of the flag: a point of $\mathcal O_2$ has no nonzero vinegar coordinate for either layer, so every central polynomial vanishes there, and a point of $\mathcal O_1$ has no nonzero vinegar coordinate for the first layer.

## Sources

- J. Ding and D. Schmidt, "Rainbow, a New Multivariable Polynomial Signature Scheme", *ACNS 2005*, LNCS 3531, Springer, 2005, Section 2 ([DOI 10.1007/11496137_12](https://doi.org/10.1007/11496137_12)) (not read; unverified).
- W. Beullens, "Improved Cryptanalysis of UOV and Rainbow", *EUROCRYPT 2021*, LNCS 12696, Springer, 2021, Section 5.1 ([DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)) (not read; unverified).

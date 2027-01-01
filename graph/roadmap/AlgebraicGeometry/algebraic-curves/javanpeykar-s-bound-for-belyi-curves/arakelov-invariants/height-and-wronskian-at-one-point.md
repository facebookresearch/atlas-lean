# Height and Wronskian bounds at the same non-Weierstrass point

Let $X$ be a smooth projective connected curve of genus $g \ge 1$ over $\overline{\mathbb{Q}}$,
and let $d = \deg_B(X)$ be its [Belyi degree](../belyi-degree.md).
There exists a non-Weierstrass point $b \in X(\overline{\mathbb{Q}})$ such that

$$
h(b) \le 6378033\,\frac{d^5}{g}
\qquad\text{and}\qquad
\log \lVert \mathrm{Wr} \rVert_{\mathrm{Ar}}(b) \le 6378028\,g d^5.
$$

Here $h$ is the canonical Arakelov height of a point with respect to the relative dualizing
sheaf. The [Arakelov norm of the Wronskian](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md)
at $b$ is the geometric mean over all embeddings $K \hookrightarrow \mathbb{C}$ of the norms at
the corresponding complex points. Here $K$ is a number field over whose ring of integers $X$
has a semistable minimal regular model on which $b$ gives a section.

## Depends on

- [Genus of a smooth proper curve](../../jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [Belyi degree](../belyi-degree.md)
- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md)

## Proof depends on

- [Belyi's theorem](../belyi-s-theorem-proof/belyi-s-theorem.md)
- [Riemann–Hurwitz for a Belyi map](riemann-hurwitz-for-belyi-maps.md)
- [A non-Weierstrass point of bounded height on a Belyi curve](../weierstrass-points-and-wronskians/non-weierstrass-point-of-bounded-height.md)
- [The Wronskian divisor of a pointed Belyi curve at complex embeddings](belyi-map-at-complex-embeddings.md), for nonvanishing at each complex point above $b$.
- [Genus, degree and branch values of the complex cover of a Belyi map](../complex-cover-of-a-belyi-map.md), to apply the complex estimate with genus $g$ and degree $d$.
- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)
- [Bound for the Wronskian differential of a Belyi cover](../weierstrass-points-and-wronskians/wronskian-bound-for-belyi-covers.md)

## Sources

- A. Javanpeykar, [*Polynomial bounds for Arakelov invariants of Belyi curves*](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf),
  Algebra & Number Theory 8 (2014), 89–140, §4.6, p. 123 (both estimates for the chosen point),
  §2.3, p. 98 (height and norm), Proposition 3.5.1, p. 111, and Theorem 4.5.2, pp. 122–123.

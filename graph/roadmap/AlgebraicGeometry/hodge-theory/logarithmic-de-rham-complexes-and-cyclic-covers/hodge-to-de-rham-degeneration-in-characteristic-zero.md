# Hodge to de Rham degeneration in characteristic zero

This node is still to be broken down. Let $X$ be a proper smooth variety over a field $k$ of
characteristic zero, with complex of algebraic differential forms $\Omega^\bullet_{X/k}$ and de Rham
cohomology $H^l_{DR}(X/k) = \mathbb{H}^l(X, \Omega^\bullet_{X/k})$. The spectral sequence of the
Hodge filtration,

$$E_1^{ab} = H^b(X, \Omega^a_{X/k}) \Longrightarrow H^{a+b}_{DR}(X/k),$$

degenerates at $E_1$. Equivalently, for every $l$ the dimension of $H^l_{DR}(X/k)$ is the sum of the
dimensions of the groups $H^b(X, \Omega^a_{X/k})$ with $a + b = l$.

Esnault and Viehweg give two routes. For a projective $X$ over $\mathbb{C}$, classical Hodge theory
gives the degeneration for holomorphic forms on the associated complex manifold, GAGA identifies that
spectral sequence with the algebraic one, and flat base change passes to any field of characteristic
zero (8.1). For a general proper smooth $X$ they record that Deligne and Illusie deduce the theorem,
by reduction to characteristic $p$, from the
[Deligne–Illusie theorem for pairs lifting to the Witt vectors of length two](deligne-illusie-for-pairs.md)
in the case $D = 0$; this is their Proposition 8.4, for which they print no proof. A good expansion has
pages for that reduction to characteristic $p$, from a source that proves it, and for the projective
case over $\mathbb{C}$.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/varieties-over-a-field/is-variety.md),
  for the proper smooth variety $X$

## Proof depends on

- [Deligne–Illusie theorem for pairs lifting to the Witt vectors of length two](deligne-illusie-for-pairs.md),
  for the degeneration in characteristic $p \ge \dim X$, to which Proposition 8.4 reduces
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md),
  for the projective case over $\mathbb{C}$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): 8.1, Theorem 8.2, Theorem 8.3 and Proposition 8.4,
  pp. 82–84.

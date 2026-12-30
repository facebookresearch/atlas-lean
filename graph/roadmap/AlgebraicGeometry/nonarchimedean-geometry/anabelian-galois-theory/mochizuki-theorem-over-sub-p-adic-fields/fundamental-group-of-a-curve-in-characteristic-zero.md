# Étale fundamental group of a curve over an algebraically closed field of characteristic zero

Let $F$ be an algebraically closed field of characteristic $0$, let $\overline{Y}$ be a smooth proper
connected curve of genus $g$ over $F$, let $y_1, \dots, y_r$ be distinct closed points of $\overline{Y}$, with
$r \ge 0$, and let $Y = \overline{Y} \setminus \{y_1, \dots, y_r\}$. Let

$$\Gamma_{g,r} = \langle a_1, b_1, \dots, a_g, b_g, c_1, \dots, c_r \mid [a_1, b_1] \cdots [a_g, b_g] \, c_1 \cdots c_r = 1 \rangle.$$

**Theorem (Grothendieck).** There is an isomorphism of profinite groups from the profinite completion of
$\Gamma_{g,r}$ to $\pi_1^{\mathrm{\acute{e}t}}(Y)$ that sends each $c_j$ to a topological generator of an inertia
subgroup at $y_j$.

Hence, for a prime $p$, the maximal pro-$p$ quotient of $\pi_1^{\mathrm{\acute{e}t}}(Y)$ is the pro-$p$
completion of $\Gamma_{g,r}$. For $r \ge 1$ the group $\Gamma_{g,r}$ is free on $2g + r - 1$ of its
generators, so this quotient is a free pro-$p$ group of rank $2g + r - 1$. The curve $Y$ is hyperbolic exactly
when $2g - 2 + r > 0$.

## Expansion

A good expansion starts by checking the statement, in particular the presentation and the generators of the inertia subgroups, against Exposé XII, Theorem 5.1, and
Exposé XIII, Corollary 2.12, of the source below. It then states and links:

- for an extension $F \subset F'$ of algebraically closed fields of characteristic $0$, the isomorphism
  $\pi_1^{\mathrm{\acute{e}t}}(Y_{F'}) \to \pi_1^{\mathrm{\acute{e}t}}(Y)$, compatible with inertia, which reduces
  the theorem to $F = \mathbb{C}$;
- Riemann's existence theorem: for $F = \mathbb{C}$, the finite étale coverings of $Y$ are the finite
  topological coverings of $Y(\mathbb{C})$, so $\pi_1^{\mathrm{\acute{e}t}}(Y)$ is the profinite completion of
  $\pi_1^{\mathrm{top}}(Y(\mathbb{C}))$;
- the presentation $\Gamma_{g,r}$ of the topological fundamental group of a compact orientable surface of
  genus $g$ with $r$ points removed, with $c_j$ the class of a loop around the $j$-th point, and the
  identification of that class with a generator of inertia.

## Depends on

- [The étale fundamental group and first étale cohomology with finite coefficients](../../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for $\pi_1^{\mathrm{\acute{e}t}}(Y)$
- [Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md), for the maximal pro-$p$ quotient

## Proof depends on

- [The étale fundamental group and first étale cohomology with finite coefficients](../../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md)

## Sources

- Alexander Grothendieck and Michèle Raynaud, *Revêtements étales et groupe fondamental* (SGA 1),
  Lecture Notes in Mathematics 224, Springer, 1971 ([doi:10.1007/BFb0058656](https://doi.org/10.1007/BFb0058656)),
  Exposé XII, Theorem 5.1 (Riemann's existence theorem) and Exposé XIII, Corollary 2.12 (the presentation)
  (not read; unverified).

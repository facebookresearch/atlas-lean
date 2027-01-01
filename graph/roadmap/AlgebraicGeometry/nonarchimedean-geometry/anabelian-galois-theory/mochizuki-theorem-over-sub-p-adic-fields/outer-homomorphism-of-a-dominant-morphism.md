# The open outer homomorphism of a dominant morphism to a hyperbolic curve

Let $k$ be a field of characteristic $0$ with algebraic closure $\bar k$ and absolute Galois group $G_k$,
let $X$ be a smooth geometrically connected variety over $k$, let $Y$ be a
[hyperbolic curve](../hyperbolic-curves-and-isomorphism-conjecture.md) over $k$, and let $\bar x$ and
$\bar y$ be geometric points of $X_{\bar k}$ and $Y_{\bar k}$. Write
$\Pi_X = \pi_1^{\mathrm{\acute{e}t}}(X, \bar x)$ and $\Delta_X = \pi_1^{\mathrm{\acute{e}t}}(X_{\bar k}, \bar x)$,
and likewise $\Pi_Y$ and $\Delta_Y$ with $\bar y$.

**Theorem.** Let $f \colon X \to Y$ be a dominant $k$-morphism. A path in $Y_{\bar k}$ from $f(\bar x)$ to
$\bar y$ gives a continuous homomorphism $f_* \colon \Pi_X \to \Pi_Y$ that is compatible with the
projections to $G_k$. Another path changes $f_*$ by conjugation with an element of $\Delta_Y$. The image
$f_*(\Pi_X)$ is an open subgroup of $\Pi_Y$.

For a prime $p$, let $\operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y^{(p)})$ be the set of
continuous homomorphisms $\Pi_X \to \Pi_Y^{(p)}$ to the
[geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md) that are
compatible with the projections to $G_k$ and have open image, up to conjugation by elements of
$\Delta_Y^{(p)}$, and let $\operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y)$ be the same set for
$\Pi_Y$ and $\Delta_Y$. Having open image is the same as being an open map, as the groups are compact. By the
theorem, $f \mapsto f_*$ defines **natural maps** on the set $\operatorname{Hom}_k^{\mathrm{dom}}(X, Y)$ of
dominant $k$-morphisms,

$$\Phi_{X,Y} \colon \operatorname{Hom}_k^{\mathrm{dom}}(X, Y) \to \operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y), \qquad \Phi^{(p)}_{X,Y} \colon \operatorname{Hom}_k^{\mathrm{dom}}(X, Y) \to \operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y^{(p)}).$$

## Depends on

- [Homotopy exact sequence for the étale fundamental group](../homotopy-exact-sequence-for-etale-fundamental-group.md)
- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves
- [Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md), for $\Pi_Y^{(p)}$ and $\Delta_Y^{(p)}$

## Proof depends on

- [Finite étale coverings of a normal scheme and its function field](../../../grothendieck-topologies/cyclic-etale-coverings/etale-coverings-of-a-normal-scheme.md),
  for the surjections from the absolute Galois groups of the function fields of $X$ and $Y$ onto $\Pi_X$ and
  $\Pi_Y$; the image of the first Galois group in the second is the open subgroup of the algebraic closure of
  the function field of $Y$ in that of $X$, a finite extension

## Expansion

A good expansion starts by checking the definition of the natural maps against the first source and the statement on the function field against the
second, at the locators below. It then has a page for the change of the path, and one for the image of the absolute Galois group of the function
field of $X$ in that of $Y$ under a dominant morphism.

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Theorem A (pp. 320–321), for the natural map from dominant morphisms to open outer homomorphisms
  (not read; unverified).
- Alexander Grothendieck and Michèle Raynaud, *Revêtements étales et groupe fondamental* (SGA 1),
  Lecture Notes in Mathematics 224, Springer, 1971 ([doi:10.1007/BFb0058656](https://doi.org/10.1007/BFb0058656)), Exposé V, Proposition 8.2, for the function field (not read; unverified).

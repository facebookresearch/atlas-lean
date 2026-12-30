# Mochizuki's theorem for hyperbolic curves over a finite extension of $\mathbb{Q}_p$

Let $p$ be a prime, let $K$ be a finite extension of $\mathbb{Q}_p$, and let $X$ and $Y$ be
[hyperbolic curves](../hyperbolic-curves-and-isomorphism-conjecture.md) over $K$, proper or not.

**Theorem (Mochizuki).** The [natural map](outer-homomorphism-of-a-dominant-morphism.md)

$$\Phi^{(p)}_{X,Y} \colon \operatorname{Hom}_K^{\mathrm{dom}}(X, Y) \to \operatorname{Hom}^{\mathrm{open,out}}_{G_K}(\Pi_X, \Pi_Y^{(p)})$$

is bijective: every continuous homomorphism $\Pi_X \to \Pi_Y^{(p)}$ over $G_K$ with open image is, up to conjugation by an element of
$\Delta_Y^{(p)}$, induced by exactly one dominant $K$-morphism $X \to Y$.

## Depends on

- [The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md)
- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves

## Proof depends on

- [A dominant morphism to a hyperbolic curve is determined by its outer homomorphism](dominant-morphisms-determined-by-outer-homomorphisms.md), for uniqueness
- [Étale fundamental group of a curve over an algebraically closed field of characteristic zero](fundamental-group-of-a-curve-in-characteristic-zero.md),
  for the coverings of $Y$ given by small open normal subgroups $N$ of $\Pi_Y^{(p)}$: their smooth compactifications
  $\overline{Y}_N$ are not hyperelliptic, and their ramification over each point of $\overline{Y} \setminus Y$ is
  unbounded
- [Riemann–Hurwitz for curves in characteristic zero](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-hurwitz-in-characteristic-zero.md),
  for the genus of $\overline{Y}_N$
- [Differentials on a $p$-adic curve as Galois-equivariant homomorphisms to $C(1)$](differentials-as-equivariant-homomorphisms.md),
  for the injective linear map $\varphi^*$ on differentials when $X$ is proper
- [An open homomorphism of $p$-adic curve groups is geometric at the generic point](open-homomorphisms-are-geometric-at-the-generic-point.md),
  applied to each $\overline{Y}_N$ and the corresponding covering $X_N$ of $X$: a homogeneous polynomial relation between
  differentials on $\overline{Y}_N$ holds after pullback by $y$, so it holds between their images under $\varphi^*$, also when the point $y$ exists only
  over a finite extension of $K$
- [Canonical embedding of a non-hyperelliptic curve](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/canonical-embedding-of-a-non-hyperelliptic-curve.md),
  for the morphism $X_N \to \overline{Y}_N$ that these relations then define; it is equivariant for $\varphi$, because $\varphi^*$ is, so
  these morphisms descend to $X \to \overline{Y}$ and induce $\varphi$, and the unbounded ramification puts the image in $Y$

## Expansion

A good expansion starts by checking the statement and the steps above against the source, Sections 12 to 14, at the locators below. It then has pages for

- the map $\varphi^*$ for curves $X$ that are not proper, into the differentials with at most simple poles at the boundary, with its naturality for the coverings of $X$; the page on
  differentials treats proper curves only, and the comparison with logarithmic poles needs its own source;
- the coverings $Y_N$ of $Y$ with a non-hyperelliptic compactification and unbounded ramification over $\overline{Y} \setminus Y$;
- the morphism to the canonical image of $\overline{Y}_N$ given by a linear map on differentials that respects homogeneous relations;
- the descent of these morphisms to a morphism $X \to Y$ that induces $\varphi$.

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Theorem 14.1 and Corollary 14.2, with Corollary 13.4 for the relations between differentials
  (not read; unverified).

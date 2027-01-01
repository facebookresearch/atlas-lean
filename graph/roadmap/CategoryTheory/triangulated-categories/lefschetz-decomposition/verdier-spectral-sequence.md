# Verdier's spectral sequence of a cohomological functor

Let $\mathcal A$ be an abelian category and let $D^b(\mathcal A)$ be its bounded derived category,
the full subcategory of the derived category on objects isomorphic to bounded complexes.
For an object $X$ of $D^b(\mathcal A)$ and an integer $q$, let $H^q(X)$ be its $q$-th cohomology object, viewed as
an object of $D^b(\mathcal A)$ concentrated in degree $0$. Use the cochain shift
$H^q(X[p])\cong H^{p+q}(X)$. Let $T$ be a covariant cohomological functor from $D^b(\mathcal A)$
to an abelian category: it preserves zero morphisms and takes each distinguished triangle
$U\to V\to W\to U[1]$ to a sequence exact at $T(V)$.
Then for every object $X$ of $D^b(\mathcal A)$ there is a spectral sequence

$$E_2^{pq} = T\bigl(H^q(X)[p]\bigr) \Longrightarrow T\bigl(X[p+q]\bigr),$$

functorial in $X$. Here $p,q\in\mathbb Z$ and $d_r$ has bidegree $(r,1-r)$ for $r\ge2$.
Convergence means that in total degree $n$ the stable terms $E_\infty^{p,n-p}$ are the
successive quotients $F^p/F^{p+1}$ of a finite decreasing filtration of $T(X[n])$.

## Expansion

- The natural identification $\tau_{\ge q}\tau_{\le q}X\cong H^q(X)[-q]$ for the canonical
  truncations of $D^b(\mathcal A)$.
- The degreewise bounded exact couple of the truncation tower, with
  $D_q^n=T((\tau_{\le q}X)[n])$ and $C_q^n=T(H^q(X)[n-q])$.
- The identification of $F^pT(X[n])$ with the image of the canonical map
  $T((\tau_{\le n-p}X)[n])\to T(X[n])$.

## Depends on

- [The derived category of an abelian category](../../homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [The two degree bounds of the canonical t-structure](../../homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/the-canonical-t-structure-on-the-derived-categor/the-two-degree-bounds-of-the-canonical-t-structu.md)
- [Exactness after applying a homological functor](../homological-functors/exactness-after-applying-a-homological-functor.md),
  the covariant convention for $T$
- [Spectral sequence pages and indexing](../../homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [Canonical upper truncation](../../homological-algebra/complexes-and-homology/embeddings-truncations-and-shapes/canonical-upper-and-lower-cochain-truncations/statement.md)
- [Canonical lower truncation](../../homological-algebra/complexes-and-homology/embeddings-truncations-and-shapes/canonical-upper-and-lower-cochain-truncations/lower-truncation.md)
- [The spectral object of truncation triangles](truncation-spectral-object.md)
- [Applying a homological functor to spectral objects](homological-functor-on-spectral-objects.md)
- [Convergence of degreewise bounded exact couples](bounded-exact-couple.md)

## Sources

- P. Deligne, *Théorème de Lefschetz et critères de dégénérescence de suites spectrales*,
  Publ. Math. IHÉS 35 (1968), 107–126, <https://doi.org/10.1007/BF02698925>: (1.1), p. 107, which
  attributes the spectral sequence to Verdier (reference [8] there, not read).

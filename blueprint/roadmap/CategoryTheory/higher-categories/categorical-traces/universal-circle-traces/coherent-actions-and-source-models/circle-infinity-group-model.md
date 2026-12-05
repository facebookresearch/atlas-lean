# The circle infinity-group and its delooping

The circle $\infty$-group $S^1$ is presented by the simplicial abelian group
$B\mathbb Z$, the bar construction on the additive group $\mathbb Z$.
Equivalently, it is presented by the singular simplicial group of the topological
group $T=\mathbb R/\mathbb Z$ (complex multiplication on the unit circle).
Its delooping $BS^1$ is $K(\mathbb Z,2)\simeq\mathbb{CP}^{\infty}$; the group
itself has type $K(\mathbb Z,1)$.

## Proof sketch

In simplicial degree $q$, send a bar simplex $(m_1,\ldots,m_q)$ to the
singular simplex with value $[\sum_{i=0}^q t_i s_i]$ at barycentric coordinates
$(t_i)$, where $s_0=0$ and $s_i=m_1+\cdots+m_i$. This is additive. An interior
face combines adjacent increments, the first face subtracts the integer $s_1$,
the last face drops the last increment, and degeneracies repeat a partial sum.
Thus this is a simplicial group homomorphism. The bar of the discrete group
$\mathbb Z$ has fundamental group $\mathbb Z$ and contractible universal cover;
$\mathbb R$ covers $T$ with deck group $\mathbb Z$. The map sends the edge $1$
to the positive loop, so it is an underlying weak equivalence. Delooping gives
the usual classifying space of the topological circle, modeled by the universal
principal circle bundle $S^\infty\to\mathbb{CP}^{\infty}$.

## Depends on

- [The infinity-category of small spaces](../../../infinity-category-theory/functors-and-equivalences/spaces-categories-and-universes/infinity-category-of-spaces.md)

## Sources

- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), [DOI](https://doi.org/10.1016/j.aim.2017.01.008), [author edition](https://arxiv.org/pdf/1511.03589v3), §2.3 before Definition 2.13, p. 13.
- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), §2.3, the model for circle-equivariant spaces, pp. 43–44.

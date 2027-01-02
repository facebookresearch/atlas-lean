# One resolution for Jannsen continuous cohomology and term evaluation

Let $\mathcal C$ be a site. Work in a universe in which its objects and arrows form sets.
Let $\mathcal A$ be its category of abelian sheaves and
$\mathrm{Ab}$ the category of abelian groups. Write $\operatorname{Tow}(\mathcal A)$ for the
category of inverse systems $F_1\leftarrow F_2\leftarrow\cdots$ in $\mathcal A$, and similarly
for $\mathrm{Ab}$. Let $\Gamma$ denote global sections and $\Gamma^{\mathbb N}$ its termwise
application to towers. Write $D^+$ for the bounded-below derived category and $R$ for the
total right derived functor.

For every $F\in\operatorname{Tow}(\mathcal A)$ there are canonical isomorphisms in
$D^+(\mathrm{Ab})$, natural in $F$:

$$
R(\Gamma\circ\varprojlim_{\mathcal A})(F)
\cong R\Gamma(R\varprojlim_{\mathcal A} F)
\cong R\varprojlim_{\mathrm{Ab}}(R\Gamma^{\mathbb N}(F)).
$$

The limits $\varprojlim_{\mathcal A}$ and $\varprojlim_{\mathrm{Ab}}$ are taken in sheaves
and in abelian groups, respectively. The object
$R\Gamma^{\mathbb N}(F)$ lies in $D^+(\operatorname{Tow}(\mathrm{Ab}))$. For each $n\ge 1$,
evaluation at $n$ gives a natural isomorphism

$$
\operatorname{ev}_n(R\Gamma^{\mathbb N}(F))\cong R\Gamma(F_n)
$$

in $D^+(\mathrm{Ab})$. One injective resolution of $F$ in the tower category computes all these
comparisons. The transition maps of $F$ need not be surjective.

On the small étale site of a scheme $X$, the degree-$i$ cohomology of any of the three
isomorphic objects in the first display is Jannsen's continuous étale cohomology
$H^i_{\mathrm{cont}}(X_{\mathrm{et}},F)$ for $i\ge 0$, the $i$-th right derived functor of
$F\mapsto H^0(X_{\mathrm{et}},\varprojlim_{\mathcal A}F)$ evaluated at $F$.

## Depends on

- [Global sections as a right adjoint](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/global-sections-as-a-right-adjoint/statement.md) and [cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)
- [Injective resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-resolutions-as-augmented-complexes/statement.md) and [the total bounded-below right derived functor](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/total-derived-functors/the-total-bounded-below-right-derived-functor/statement.md)
- [The derived limit of an inverse system of abelian groups](derived-limit-computed-by-the-product-complex.md)

## Proof depends on

- [Injective towers for both orders of global sections and limit](injective-towers-for-both-orders-of-global-sections-and-limit.md)
- [Right adjoints preserve limits](../../../CategoryTheory/adjunctions-and-kan-extensions/right-adjoints-preserve-limits.md) for the comparison before derivation
- [Mapping an injective resolution](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-comparison/map-injective-resolution.md) for exact evaluation at $n$
- [Right derived functors from injective resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md) for the cohomology in each degree

## Sources

- The result is derived here. The definition of continuous étale cohomology is that of U. Jannsen,
  *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §3, p. 216 (not read; unverified).

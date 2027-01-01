# Čech comparison for an acyclic covering

Let $F$ be a sheaf of abelian groups on a site $\mathcal C$, and let
$\mathcal U=(U_i\to U)_{i\in I}$ be one of its specified covering families.
For any $V\to U$ the pullbacks $U_i\times_U V$ exist and the family of their
projections to $V$ is a covering. Write $H^q(V,F)$ for the $q$th right derived
functor of sections over $V$ evaluated at $F$.

For every $p\ge 0$ and every ordered tuple $\mathbf i=(i_0,\ldots,i_p)\in I^{p+1}$,
including tuples with repeated entries, set
$U_{\mathbf i}=U_{i_0}\times_U\cdots\times_U U_{i_p}$. Suppose that

$$
H^q(U_{\mathbf i},F)=0
\qquad\text{for every such tuple and every } q>0.
$$

Then for every $n\ge 0$ the Čech comparison gives an isomorphism

$$
\check H^n(\mathcal U,F)\;\xrightarrow{\ \sim\ }\;H^n(U,F).
$$

The group on the left is for this one covering, not a limit over refinements.
Its complex has $\prod_{\mathbf i\in I^{p+1}}F(U_{\mathbf i})$ in degree $p\ge 0$,
with differential the alternating sum of restrictions along the projections
omitting one factor, starting with sign $+1$.

## Depends on

- [Grothendieck topologies](../grothendieck-topologies-and-coverages/grothendieck-topology.md)
- [The abelian category of sheaves](../sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)
- [Right derived functors](../../homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)
- [The Čech complex of a presheaf](cech-complex-of-a-presheaf.md), using the indicated fibre products

## Proof depends on

- [The Čech spectral sequence of a covering](cech-spectral-sequence.md)
- [Convergence and the induced filtration](../../homological-algebra/spectral-sequences/convergence-and-extensions.md)

## Sources

- Mathlib, [`CategoryTheory.cechComplexFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Cech.lean#L64),
  for the complex when the slice over $U$ has finite products.
- The Stacks Project authors, *The Stacks Project*, revision
  `c304430680067bbf297f5de395d173e0d2e42e3a` (2026), *Sites*,
  [Definition 7.6.2](https://stacks.math.columbia.edu/tag/00VH); *Cohomology on Sites*,
  [Lemma 21.10.7](https://stacks.math.columbia.edu/tag/03F7) and its proof,
  [Lemma 21.10.3](https://stacks.math.columbia.edu/tag/03AX) for the comparison,
  and [§21.8](https://stacks.math.columbia.edu/tag/03AK), equation (21.8.0.1)
  and Definition 21.8.1 for the complex (not read; unverified).

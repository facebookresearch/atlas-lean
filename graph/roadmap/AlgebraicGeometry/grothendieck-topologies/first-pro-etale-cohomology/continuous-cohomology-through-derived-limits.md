# Continuous cohomology of an inverse system through derived limits

Let $\mathcal{C}$ be a site, $\mathrm{Ab}(\mathcal{C})$ the category of abelian sheaves on it, and
$\mathrm{Ab}(\mathcal{C})^{\mathbb{N}}$ the category of inverse systems $F = (F_n)_{n \ge 1}$ of abelian
sheaves on $\mathcal{C}$. Both are abelian categories with enough injectives. Write
$\Gamma \colon \mathrm{Ab}(\mathcal{C}) \to \mathrm{Ab}$ for the global sections functor
$H^0(\mathcal{C}, -)$, the maps from the terminal sheaf of sets, and
$\Gamma^{\mathbb{N}} \colon \mathrm{Ab}(\mathcal{C})^{\mathbb{N}} \to \mathrm{Ab}(\mathbb{N})$ for the functor
$(F_n) \mapsto (\Gamma(F_n))$ to inverse systems of abelian groups.

For every inverse system $F$ there are canonical isomorphisms in $D^+(\mathrm{Ab})$

$$R(\Gamma \circ \varprojlim)(F) \cong R\Gamma(R\varprojlim F) \cong R\varprojlim(R\Gamma^{\mathbb{N}}(F)),$$

and for every $n$ the $n$-th term of $R\Gamma^{\mathbb{N}}(F)$ is $R\Gamma(F_n)$. The derived limits
are those of inverse systems of abelian sheaves in the middle term and of abelian groups in the last one.

For the small étale site of a scheme, the left side computes Jannsen's continuous étale cohomology,
the right derived functors of $(F_n) \mapsto H^0(X_{\mathrm{et}}, \varprojlim_n F_n)$.

## Expansion

A good expansion adds pages for these general facts: a functor between abelian categories with an exact left
adjoint preserves injective objects; $\varprojlim$, $\Gamma$, $\Gamma^{\mathbb{N}}$ and the evaluations
$(F_n) \mapsto F_m$ all have exact left adjoints; and the right derived functor of a composite of left
exact functors is the composite of the right derived functors when the first functor preserves
injective objects.

## Depends on

- [The derived limit of an inverse system of abelian groups is computed by the product complex](derived-limit-computed-by-the-product-complex.md), for $R\varprojlim$ on inverse systems of abelian groups
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md),
  for the derived global sections of an abelian sheaf

## Proof depends on

- [Enough injectives for inverse sequences](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/enough-injectives-sequential.md),
  for the injective resolutions of inverse systems of sheaves
- [Grothendieck abelian categories have enough injectives: statement](../../../CategoryTheory/additive-and-abelian-categories/grothendieck-categories-and-embedding-theorems/grothendieck-abelian-categories-have-enough-inje/statement.md),
  for the injective resolutions of abelian sheaves

## Sources

- The result is derived here. The definition of continuous étale cohomology is that of U. Jannsen,
  *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §3, p. 216 (not read; unverified).

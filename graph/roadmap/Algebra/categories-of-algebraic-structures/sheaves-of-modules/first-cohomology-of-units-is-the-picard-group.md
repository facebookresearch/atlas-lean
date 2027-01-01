# First cohomology of the units of a locally ringed site is its Picard group

Let $(\mathcal{C}, \mathcal{O})$ be a locally ringed site (Stacks Project, Modules on Sites, Definition
18.40.4, Tag 04EU), with sheaf of units $\mathcal{O}^*$ and Picard group $\operatorname{Pic}(\mathcal{O})$ as
in [The Picard group of a ringed site](picard-group-of-a-ringed-site.md). There is a canonical isomorphism of
abelian groups

$$H^1(\mathcal{C}, \mathcal{O}^*) \cong \operatorname{Pic}(\mathcal{O}).$$

It sends the class of an invertible module $\mathcal{L}$ to the class of the $\mathcal{O}^*$-torsor
$\mathcal{L}^*$ whose sections over $U$ are the $s \in \mathcal{L}(U)$ for which multiplication by $s$ is an
isomorphism $\mathcal{O}_U \to \mathcal{L}_U$, through the bijection between isomorphism classes of
$\mathcal{O}^*$-torsors and $H^1(\mathcal{C}, \mathcal{O}^*)$.

## Depends on

- [The Picard group of a ringed site](picard-group-of-a-ringed-site.md)

## Proof depends on

- [Torsors and first cohomology](../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md),
  for the bijection between isomorphism classes of torsors under an abelian sheaf and its first cohomology

## Sources

- The Stacks Project, Cohomology on Sites, Lemma 21.6.1 (Tag 040E),
  <https://stacks.math.columbia.edu/tag/040E>, and its proof: the torsor $\mathcal{L}^*$ of an invertible
  module, which has sections locally on a locally ringed site (Modules on Sites, Lemma 18.40.7, Tag 0B8Q);
  injectivity, since a torsor is trivial exactly when it has a global section (Lemma 21.4.2, Tag 03AI);
  surjectivity, by building an invertible module from a torsor; and the identification of torsor classes
  with $H^1$ (Lemma 21.4.3, Tag 03AJ).

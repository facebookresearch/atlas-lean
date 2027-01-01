# Descent data and sheaves whose restrictions are representable

A sheaf that becomes a scheme after restriction to each member of a covering is the same thing as
schemes over the members together with gluing data.

Work with one of the Zariski, étale, smooth, syntomic and fppf topologies, on a big site of schemes
over a base $S$ in that topology, and fix a covering $\{S_i \to S\}_{i \in I}$ of $S$ in this site.
Write $h_U$ for the sheaf represented by $U$. For a sheaf $F$ on the site, the product
$h_{S_i} \times F$ is the restriction of $F$ to $S_i$.

1. Suppose that for every $i$ a scheme $X_i$ of the site represents $h_{S_i} \times F$. Comparing the
   two restrictions of $F$ to $S_i \times_S S_{i'}$ gives isomorphisms $\varphi_{ii'}$, and
   $(X_i, \varphi_{ii'})$ is a descent datum relative to the covering. This restriction functor is an
   equivalence from the category of such sheaves $F$ to the category of descent data all of whose
   schemes $X_i$ lie in the site.
2. The inverse functor glues the sheaves $h_{X_i}$ along the $\varphi_{ii'}$.
3. $F$ itself is representable exactly when its descent datum is effective, that is, comes by base
   change from a single scheme over $S$.

## Depends on

- [Effective fpqc descent for affine morphisms](../../../../algebraic-stacks/flat-descent/effective-fpqc-descent-for-affine-morphisms.md),
  for descent data of schemes relative to a covering and their effectivity

## Sources

- The Stacks Project, Lemma 35.39.1 (Tag 02W5), <https://stacks.math.columbia.edu/tag/02W5>.

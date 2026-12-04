# Formal manifolds

Let $\mathcal E$ be cartesian closed with finite limits, let $k$ be an external
commutative ring, and let $R$ be a commutative $k$-algebra object. Fix $n\geq0$.

A **formal $n$-dimensional manifold** relative to $(k,R)$ is an object $M$
admitting an externally indexed family of monic formally étale maps

$$
\{\phi_i:U_i\rightarrowtail M\}_{i\in I},
$$

jointly epimorphic, with every $U_i$ an $n$-dimensional model object. Such a
family is an **atlas**, and its maps are **charts**. The model-object condition
means that $U_i$ admits a monic formally étale map into $R^n$.

Joint epimorphy means that for every object $Z$ and $h_1,h_2:M\to Z$, the
equalities $h_1\phi_i=h_2\phi_i$ for all $i$ imply $h_1=h_2$. If the coproduct
$\coprod_iU_i$ exists, this is equivalent to its map to $M$ being epic. The
indexing family is external; no coproduct, topos, or Kock–Lawvere axiom is
assumed in this atlas predicate. Use $R^0=1$ for dimension zero.

## Depends on

- [Model objects](model-object.md)
- [Formally open subobjects](formally-open-subobject.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.17, the external-family convention at
  the start of the section and the formal-manifold definition immediately
  before Lemma 17.2. The predicate uses the restriction-square definition
  (17.1); the additional KL and exactness assumptions of the section are used
  by its subsequent theorems, not by the atlas datum.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).

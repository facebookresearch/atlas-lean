# Finite products of D-étale maps

Let $\mathcal E$ be cartesian closed with finite limits and let $\mathcal D$
be an external class of arrows of $\mathcal E$. For a finite external index
set $I$, suppose $f_i:A_i\to B_i$ is $\mathcal D$-étale for every $i\in I$.
Then the induced product morphism

$$
\prod_{i\in I}f_i:\prod_{i\in I}A_i\longrightarrow\prod_{i\in I}B_i
$$

is $\mathcal D$-étale. This includes the empty product, the identity of the
terminal object. No ring object, KL axiom or characteristic hypothesis is
required. Applied to the class of augmentation points of Weil spectra, it
states closure of formally étale maps under finite products.

## Proof sketch

For $j:J\to K$ in $\mathcal D$, exponentiation by $J$ and by $K$ preserves
finite products. Under the canonical product isomorphisms, the restriction
square of $\prod_i f_i$ is the product of the restriction pullback squares
of the $f_i$, hence is a pullback. Equivalently, the componentwise unique
parameterized lifts assemble into the unique product lift. For $I$ empty,
use that an isomorphism is $\mathcal D$-étale.

## Depends on

- [The restriction-square definition of D-étaleness](../formally-etale-maps-and-formal-manifolds/formally-etale-map.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

- [Isomorphisms are D-étale](isomorphisms-are-d-etale.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.17, the binary-product argument
  immediately after (17.1), followed by “Similarly for several factors.”
  The argument is in the generic $\mathcal D$ setting, before any KL
  specialization. Proposition I.19.2(i) supplies isomorphisms, including
  the empty-product case.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).

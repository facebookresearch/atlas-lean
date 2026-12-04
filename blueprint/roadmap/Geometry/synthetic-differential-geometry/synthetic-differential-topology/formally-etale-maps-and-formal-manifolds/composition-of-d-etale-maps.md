# Composition of D-étale maps

Let $\mathcal E$ be cartesian closed with finite limits and let $\mathcal D$
be an external class of arrows of $\mathcal E$. If $f:A\to B$ and $g:B\to C$
are $\mathcal D$-étale, then $gf:A\to C$ is $\mathcal D$-étale.

Here $\mathcal D$-étaleness means that, for every $j:J\to K$ in $\mathcal D$,
the restriction square $A^K\to B^K$ over $A^J\to B^J$ is a pullback.
The assertion uses no ring object or KL axiom. It applies in particular to
the augmentation-point class defining formal étaleness.

## Proof sketch

For each $j$, paste the restriction pullback square for $f$ with that for
$g$. The outer rectangle is the restriction square for $gf$ and is a
pullback. Equivalently, the parameterized lifting problem for $gf$ is solved
by lifting through $g$, then through $f$, with uniqueness at both steps.

## Depends on

- [The restriction-square definition of D-étaleness](formally-etale-map.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.17, the composition statement between
  (17.1) and (17.2), before the specialization to Weil spectra and its standing
  KL assumptions.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).

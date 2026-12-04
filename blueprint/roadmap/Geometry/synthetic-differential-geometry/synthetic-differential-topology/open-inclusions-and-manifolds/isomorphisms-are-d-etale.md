# Isomorphisms are D-étale

Let $\mathcal E$ be cartesian closed with finite limits, let $\mathcal D$
be an external class of arrows of $\mathcal E$, and let $f:A\to B$ be an
isomorphism. Then $f$ is $\mathcal D$-étale: for every $j:J\to K$ in
$\mathcal D$, the restriction square

$$
\begin{array}{ccc}
A^K&\xrightarrow{f^K}&B^K\\
A^j\downarrow&&\downarrow B^j\\
A^J&\xrightarrow{f^J}&B^J
\end{array}
$$

is a pullback. This holds for any class $\mathcal D$, without a ring object,
KL axiom or exactness beyond finite limits. In particular, every isomorphism
is formally étale for the class of augmentation points of Weil spectra.

## Proof sketch

Both horizontal arrows are isomorphisms, with inverses induced by $f^{-1}$.
A commutative square with both horizontal arrows invertible is a pullback;
equivalently, apply $f^{-1}$ to the target map in any parameterized lifting
problem. The lift restricts to the given source map and is unique.

## Depends on

- [The restriction-square definition of D-étaleness](../formally-etale-maps-and-formal-manifolds/formally-etale-map.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, Proposition I.19.2(i), which states that
  the class of formally étale maps contains all isomorphisms, and its
  pullback-diagram proof; §I.17, (17.1), for the generic $\mathcal D$-étale
  restriction square. That proof applies to any $\mathcal D$ and needs no
  KL hypothesis.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).

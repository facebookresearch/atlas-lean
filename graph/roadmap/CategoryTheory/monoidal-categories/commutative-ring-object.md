# Commutative ring object in a cartesian monoidal category

Let $\mathcal C$ be a cartesian monoidal category with a braiding, and let $R$ be an object of
$\mathcal C$. A **commutative ring object** is a
[ring object](ring-object.md) whose multiplicative monoid is commutative.

In addition to the additive commutative-group, multiplicative monoid and distributivity laws, the
multiplication morphism satisfies

$$
\cdot\,\circ\,\beta_{R,R}=\cdot,
$$

where $\beta$ is the chosen braiding. In generalized-element notation this is $ab=ba$ for all
$a,b:T\to R$, for every parameter object $T$. The structure contains the ring operations and
laws; no field, nontriviality or characteristic hypothesis is imposed.

## Sources

- Mathlib, [`CategoryTheory.CommRingObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Ring.lean#L114 "CategoryTheory.CommRingObj"),
  `Mathlib.CategoryTheory.Monoidal.Ring`, at the pinned revision.

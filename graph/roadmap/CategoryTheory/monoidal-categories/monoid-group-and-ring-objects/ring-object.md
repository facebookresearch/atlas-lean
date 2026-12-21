# Ring object in a cartesian monoidal category

Let $\mathcal C$ be a cartesian monoidal category with a braiding, and let $R$ be an object of
$\mathcal C$. A **ring object** equips $R$ with a commutative additive group structure and a
multiplicative monoid structure, with left and right distributivity.

Thus the chosen morphisms $+:R\times R\to R$, $0:1\to R$, $-:R\to R$,
$\cdot:R\times R\to R$ and $1_R:1\to R$ satisfy the commutative-group and monoid laws, and

$$
a(b+c)=ab+ac,\qquad (a+b)c=ac+bc.
$$

These are identities of morphisms, equivalently identities for all generalized elements with a
common parameter object. Multiplication need not be commutative. The two distributivity fields
are part of the structure, not a commutativity assumption on multiplication.

## Sources

- Mathlib, [`CategoryTheory.RingObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Ring.lean#L83 "CategoryTheory.RingObj"),
  `Mathlib.CategoryTheory.Monoidal.Ring`, at the pinned revision.

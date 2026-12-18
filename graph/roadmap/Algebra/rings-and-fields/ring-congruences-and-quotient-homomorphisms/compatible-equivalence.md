# Congruence for addition and multiplication

Let $R$ be a set with two binary operations, written $+$ and $\cdot$. A **ring congruence** on this structure is an equivalence relation $C$ on $R$ for which, whenever $x\mathrel C x'$ and $y\mathrel C y'$, one has both

$$
 (x+y)\mathrel C(x'+y')\qquad\text{and}\qquad(xy)\mathrel C(x'y').
$$

No identities for the operations are required: in particular, a unit, a zero, associativity and distributivity are not assumptions. The carrier may be empty.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Definition 5.1, p. 35, specialized to two binary operations. The book requires a nonempty carrier in Definition 1.3, p. 23; the pinned definition does not.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingCon](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Defs.lean#L37 "RingCon").

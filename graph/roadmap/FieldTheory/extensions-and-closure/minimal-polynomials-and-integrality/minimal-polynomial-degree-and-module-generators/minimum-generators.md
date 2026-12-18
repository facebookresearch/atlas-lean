# The least number of module generators bounds the minimal-polynomial degree

Let $A$ be a commutative ring with identity, and let $B$ be an associative unital $A$-algebra that is finitely generated as an $A$-module. Write $g_A(B)$ for the least size of a set that spans $B$ as an $A$-module. For $x\in B$, let $m_{A,x}\in A[T]$ be a monic polynomial of least degree among the monic polynomials annihilating $x$. Then

$$\operatorname{natdeg}(m_{A,x})\le g_A(B).$$

Coefficients act through the structure map $A\to B$. A monic annihilator exists under the module-finiteness hypothesis; the bound concerns its least possible degree and does not require uniqueness of the polynomial. The natural degree of the zero polynomial is zero. Neither a basis of $B$ nor commutativity of $B$ is required.

## Related results

- [The determinant trick for a chosen family of generators](../../../../RingTheory/modules/nakayama-and-finite-modules/matrix-on-generators.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Theorem (10.2), p. 60, for the determinant trick: the matrix describing an endomorphism on a chosen generating family supplies an annihilating polynomial. The degree bound on an algebra element is the pinned result below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [minpoly.natDegree_le_spanFinrank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Finite.lean#L29 "minpoly.natDegree_le_spanFinrank").

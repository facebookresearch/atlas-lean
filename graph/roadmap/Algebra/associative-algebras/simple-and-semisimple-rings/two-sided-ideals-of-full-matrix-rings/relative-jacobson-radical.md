# The Jacobson radical of an entrywise matrix ideal

Let $R$ be an associative ring with identity, $I$ any two-sided ideal of $R$, and $S$ a finite index set with decidable equality. For an ideal $K$ of a ring $A$ that is two-sided, write $J_A(K)$ for the intersection of all **maximal left ideals** of $A$ containing $K$, with an empty intersection meaning $A$. Then

$$J_{M_S(R)}\bigl(M_S(I)\bigr)=M_S\bigl(J_R(I)\bigr).$$

Thus the radical on the left is taken relative to the given ideal, not necessarily relative to zero. The statement does not require $I$ to be proper or $S$ to be nonempty.

## Sources

- [*Matrix ring*](https://encyclopediaofmath.org/index.php?title=Matrix_ring&oldid=39111), *Encyclopedia of Mathematics*, oldid 39111, two-sided ideals paragraph.
- The statement on this page is proved here in Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TwoSidedIdeal.jacobson_matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L352 "TwoSidedIdeal.jacobson_matrix").

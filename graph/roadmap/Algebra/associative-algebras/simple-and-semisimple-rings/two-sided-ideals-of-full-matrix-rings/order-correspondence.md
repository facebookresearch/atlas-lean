# The inclusion order on two-sided ideals of a matrix ring

Let $R$ be a ring with identity; associativity of multiplication is not required. Let $S$ be a nonempty finite set with decidable equality. Sending a two-sided ideal $I$ of $R$ to the matrices whose entries all belong to $I$ gives an order isomorphism

$$\{\text{two-sided ideals of }R\}\ \cong\ \{\text{two-sided ideals of }M_S(R)\},$$

where both sides are ordered by inclusion. In particular every two-sided ideal of the matrix ring has this form for a unique $I$, and $M_S(I)\subseteq M_S(I')$ if and only if $I\subseteq I'$. The classification is not a classification of arbitrary left or right ideals.

## Sources

- [*Matrix ring*](https://encyclopediaofmath.org/index.php?title=Matrix_ring&oldid=39111), *Encyclopedia of Mathematics*, oldid 39111, two-sided ideals paragraph.
- The statement on this page is proved here in Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TwoSidedIdeal.orderIsoMatrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L305 "TwoSidedIdeal.orderIsoMatrix").

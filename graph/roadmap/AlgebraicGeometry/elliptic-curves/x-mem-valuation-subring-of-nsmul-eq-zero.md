# Torsion points whose order is a unit of a valuation subring are integral

Let $K$ be a
field with decidable equality, $A$ a valuation subring of $K$, and $W$ an elliptic curve over $K$
(`[W.IsElliptic]`) whose coefficients $a_1, a_2, a_3, a_4, a_6$ lie in $A$. Let $n$ be a natural
number that is a unit of $A$ (`(n : K) ∉ A.nonunits`). If an affine point $(x, y)$ of $W$
satisfies $n \cdot (x, y) = 0$, then $x \in A$.

This exposes the integrality step of `good_reduction_torsion_unramified` in this file.

# Equal first rows differ by a lower transvection

For a commutative ring $A$, an ideal $\mathfrak q$ and matrices $U,V\in SL_2(A,\mathfrak q)$ with equal first rows, there is $t\in\mathfrak q$ such that $V=e_{21}(t)U$.

## Proof sketch

Write the common first row as $(a,b)$ and the second rows as $(c,d)$ and $(c',d')$. Multiplication by the adjugate gives $VU^{-1}=\begin{pmatrix}1&0\\c'd-d'c&1\end{pmatrix}$. Its lower-left entry lies in $\mathfrak q$ because both matrices reduce to the identity.

## Depends on

- [Congruence special-linear group](../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/congruence-special-linear-group.md)
- [Elementary transvection in the special-linear group](../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/elementary-special-linear-transvection.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Lemma 5.3, first-row cosets and the displayed inverse calculation, printed p.101.

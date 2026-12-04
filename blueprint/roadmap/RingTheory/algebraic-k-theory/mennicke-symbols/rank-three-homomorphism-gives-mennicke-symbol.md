# An elementary-trivial rank-three homomorphism gives a Mennicke symbol

Let $A$ be a commutative ring, $C$ a group, and $h:SL_3(A)\to C$ a homomorphism with $h(e_{ij}(t))=1$ for every elementary transvection. There is a unique Mennicke symbol $\sigma:W_A(A)\to C$ such that $\sigma(a,b)=h(\operatorname{diag}(U,1))$ whenever $U\in SL_2(A)$ has first row $(a,b)$.

## Proof sketch

Completion gives $U$, and the first-row fiber lemma makes its value independent of the completion. Here the relative ideal is the unit ideal $A$, so the elementary coefficients are unrestricted. Right elementary operations prove normalization and elementary invariance. For multiplicativity use the complete 3-by-3 calculation in Theorem 5.4. With $w_{ij}=e_{ij}(1)e_{ji}(-1)e_{ij}(1)$, its permutations are $\varepsilon_1=(w_{12}w_{23})^{-1}$ and $\varepsilon_5=w_{13}$. The intervening corrections are $\varepsilon_2=e_{13}(c_2)$, $\varepsilon_3=e_{21}(-c_1d_2)e_{31}(b_2)$ and $\varepsilon_4=e_{12}(-b_1)$, where $(c_i,d_i)$ are the second rows of the two input completions. They obtain a rank-two block with first row $(a,b_1b_2)$. Every correction has $h$-value $1$, so the resulting value is the product of the two input values.

## Depends on

- [Mennicke symbol](mennicke-symbol.md)
- [Finite special-linear matrix group](../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/finite-special-linear-matrix-group.md)
- [Elementary transvection in the special-linear group](../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/elementary-special-linear-transvection.md)
- [Group](../../../GroupTheory/group-basics/group.md)

## Proof depends on

- [Completion of a relative unimodular pair](relative-unimodular-pair-completion.md)
- [Equal first rows differ by a lower transvection](first-row-fiber-is-lower-transvection.md)
- [Determinant of an upper block-triangular matrix](../../../LinearAlgebra/determinants-and-matrix-identities/schur-complements/block-matrix-determinants/upper-block-triangular-determinant.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Theorem 5.4 and Lemma 5.5, complete rank-three calculation, printed pp.101–103.

# Faugère's F4 algorithm via symbolic preprocessing

Faugère's $F_4$ algorithm is defined as the batch linear-algebra variant of Buchberger's algorithm that selects critical pairs at minimal degree, assembles a sparse Macaulay submatrix by symbolic preprocessing, and reduces all selected pairs simultaneously.

Let $k$ be a field, $\prec$ a monomial order on $k[x_1, \dots, x_n]$, and $F = (f_1, \dots, f_m)$ a finite list of nonzero polynomials generating an ideal $I$. Maintain a current basis $G$ and a set $P$ of critical pairs $(g_i, g_j)$ with $g_i, g_j \in G$.

We define each iteration of *Faugère's $F_4$ algorithm* in four steps until $P = \emptyset$:

1. **Selection:** Choose a nonempty subset $P_d \subseteq P$ of critical pairs (typically all pairs of minimal sugar or lcm degree $d$) and remove $P_d$ from $P$. For each $(g_i, g_j) \in P_d$ with $\gamma = \mathrm{lcm}(\mathrm{LM}(g_i), \mathrm{LM}(g_j))$, place both half-S-polynomial multiples $(\gamma / \mathrm{LM}(g_i)) g_i$ and $(\gamma / \mathrm{LM}(g_j)) g_j$ into the working row list $L$.
2. **Symbolic preprocessing:** Repeatedly scan every monomial $u$ appearing in polynomials of $L$ that has not yet been marked as processed: if some $g \in G$ satisfies $\mathrm{LM}(g) \mid u$, select one such reducer $g$ and append $(u / \mathrm{LM}(g)) g$ to $L$. Stop when every monomial occurring in $L$ has been inspected.
3. **Sparse linear algebra:** Assemble the matrix $M(L)$ of coefficients of $L$ with columns sorted strictly decreasing under $\prec$, and compute its row echelon form $\widetilde{M}(L)$ over $k$.
4. **Update:** Extract every nonzero row of $\widetilde{M}(L)$ whose leading monomial is not in $\{\mathrm{LM}(h) : h \in L\}$, adjoin these new polynomials to $G$, and update $P$ using Buchberger's product and chain criteria.

Informally, because $M(L)$ contains every selected S-polynomial together with all candidate reducers in $G$, row-reducing $M(L)$ performs simultaneous top-reduction of the batch $P_d$.

## Depends on

- [Macaulay matrix of a polynomial system](macaulay-matrix.md)
- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Buchberger's criterion](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis-of-s-polynomial.md)
- [Buchberger's algorithm terminates with a Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/buchberger-algorithm-terminates.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

None.

## Sources

- J.-C. Faugère, "A new efficient algorithm for computing Gröbner bases ($F_4$)", *Journal of Pure and Applied Algebra* 139(1–3), 1999, Sections 2–3, Algorithm $F_4$ ([DOI 10.1016/S0022-4049(99)00005-5](https://doi.org/10.1016/S0022-4049(99)00005-5)).
- D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015, Chapter 10, Section 3 ([DOI 10.1007/978-3-319-16721-3](https://doi.org/10.1007/978-3-319-16721-3)).

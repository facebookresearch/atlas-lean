# Hadamard's determinant inequality

For every natural number $n$ and every $n \times n$
complex matrix $A = (a_{ij})$,

$$|\det A| \le \prod_{i=1}^{n} \Big( \sum_{j=1}^{n} |a_{ij}|^2 \Big)^{1/2},$$

that is, the absolute value of the determinant of $A$ is at most the product of the Euclidean
lengths of its rows.

## Equality when a row can vanish

If a row is zero, both sides vanish, with no restriction on the angles between the other rows. Otherwise equality holds exactly when the rows are pairwise orthogonal for the Hermitian inner product. Indeed, dependence makes the determinant zero while the product is positive. For independent rows the determinant is unchanged by successive subtraction of projections onto earlier rows. Equality in the product of the length bounds forces equality at every step, so every subtracted projection was zero. For example, the rows $(0,e_1,e_1)$ in dimension three attain equality without being pairwise orthogonal.

For a Hermitian positive semidefinite matrix $G=AA^*$, its diagonal entries are the squared row lengths and its off-diagonal entries are the Hermitian row pairings. Thus $\det G=\prod_i G_{ii}$ exactly when $G$ is diagonal or has a zero diagonal entry. A zero $G_{ii}$ makes the $i$-th row of $A$ zero and hence the entire $i$-th row and column of $G$ zero.

## Sources

- J. Hadamard, Résolution d'une question relative aux déterminants, Bulletin des Sciences Mathématiques 17 (1893), 240–246.
- Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne* (2025–26), [§1.11, p. 49](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=49), [Exercise E.9, p. 38](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=38) and [its answer, pp. 63–64](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=63), and [Exercise E.54, p. 142](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=142) and [its answer, p. 153](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=153). The diagonal-only equality condition for E.9 needs the zero-diagonal alternative on the semidefinite boundary; E.54 assumes invertibility.

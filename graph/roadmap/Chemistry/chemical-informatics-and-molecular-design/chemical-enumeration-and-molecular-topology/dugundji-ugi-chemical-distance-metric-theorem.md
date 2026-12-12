# Dugundji–Ugi constitutional chemistry and chemical distance metric theorem

Ensembles of molecules on a fixed collection of atoms are encoded by integer be-matrices; reactions are additive reaction matrices conserving valence electrons, and the entrywise $\ell^1$ distance is a metric, with even values, that descends to a metric on constitutional isomer classes.

Fix a finite list of atoms $1,\dots,n$ with chemical elements $\mathrm{el}(i)$. A *be-matrix* (bond–electron matrix) is a symmetric matrix $B\in\mathbb Z_{\ge0}^{n\times n}$ whose off-diagonal entry $b_{ij}$ is the formal bond order between atoms $i$ and $j$ and whose diagonal entry $b_{ii}$ is the number of free (unshared) valence electrons on atom $i$; the total number of valence electrons is $\sigma(B)=\sum_{i,j}b_{ij}$ (each bond of order $k$ contributes $2k$). A be-matrix describes an *ensemble of molecules*, the molecules being the connected components of the graph on $\{1,\dots,n\}$ whose edges are the pairs with $b_{ij}>0$. For $N\in\mathbb Z_{\ge0}$ let $\mathcal B_N$ be the set of be-matrices with $\sigma(B)=N$. A *reaction matrix* is a symmetric integer matrix $R$ with $\sum_{i,j}r_{ij}=0$. Let $\mathfrak S$ be the group of permutations $p$ of $\{1,\dots,n\}$ with $\mathrm{el}(p(i))=\mathrm{el}(i)$, acting by $(p\cdot B)_{ij}=b_{p^{-1}(i)p^{-1}(j)}$.

**Theorem.**

1. (Fundamental equation) For $B,E\in\mathcal B_N$ the matrix $R=E-B$ is a reaction matrix, and conversely $B+R\in\mathcal B_N$ for $B\in\mathcal B_N$ and a reaction matrix $R$ exactly when $B+R$ has nonnegative entries. Reaction matrices form an abelian group under addition, so successive reactions compose by adding their matrices.
2. The *chemical distance* $d(B,E)=\sum_{i,j}\lvert e_{ij}-b_{ij}\rvert$ is a metric on $\mathcal B_N$ with values in $2\mathbb Z_{\ge0}$.
3. $d$ is $\mathfrak S$-invariant, and

$$d_{\min}([B],[E])=\min_{p\in\mathfrak S}d(p\cdot B,E)$$

is a well-defined metric on the set $\mathcal B_N/\mathfrak S$ of ensembles up to renumbering of like atoms (constitutional isomer classes of ensembles).

## Context

Graduate chemical informatics. Dugundji and Ugi's algebraic model of constitutional chemistry underlies computer-assisted reaction planning: the minimum chemical distance between educt and product ensembles measures how many valence electrons must be redistributed and is used to rank reaction pathways.

## Depends on

None.

## Proof depends on

None.

## Expansion

(1) Symmetry, integrality and $\sum r_{ij}=\sigma(E)-\sigma(B)=0$ are immediate, and closure under addition and negation is clear. (2) $d$ is the $\ell^1$ norm of $E-B$ restricted to $\mathcal B_N$, so it is symmetric, satisfies the triangle inequality and vanishes only for $E=B$; since $\sum_{i,j}(e_{ij}-b_{ij})=0$, the positive and negative parts have equal sums and $d$ is twice their common value. (3) $p$ permutes entries, so $d(p\cdot B,p\cdot E)=d(B,E)$; for a finite group acting by isometries, $\min_pd(p\cdot B,E)$ depends only on the orbits, is symmetric because $d(p\cdot B,E)=d(B,p^{-1}\cdot E)$, vanishes exactly when the orbits coincide, and satisfies the triangle inequality by composing minimizing permutations. Missing prerequisites on the graph: be-matrices and their valence-electron count, the $\ell^1$ metric on integer matrices, and quotient metrics for finite isometric group actions.

## Sources

- James Dugundji and Ivar Ugi, *An algebraic model of constitutional chemistry as a basis for chemical computer programs*, Fortschritte der Chemischen Forschung (1973), 19–64. <https://doi.org/10.1007/bfb0051317>

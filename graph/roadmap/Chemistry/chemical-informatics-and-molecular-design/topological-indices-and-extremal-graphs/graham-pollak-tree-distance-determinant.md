# Graham-Pollak Determinant and Inertia of Tree Distance Matrices

The distance matrix of every tree on $n\ge 2$ vertices has determinant $(-1)^{n-1}(n-1)2^{n-2}$, independent of the tree's shape, and has exactly one positive and $n-1$ negative eigenvalues.

Let $T$ be a tree with vertices $v_1,\dots,v_n$, $n\ge 2$, and let $D(T)$ be the real symmetric $n\times n$ matrix with entries $D_{ij}=d(v_i,v_j)$, the shortest-path distances in $T$. Then

$$
\det D(T)=(-1)^{n-1}(n-1)\,2^{n-2},
$$

and, counting eigenvalues with multiplicity, $D(T)$ has exactly one positive eigenvalue and exactly $n-1$ negative eigenvalues; in particular $D(T)$ is nonsingular.

## Context
Distance matrices underlie many molecular descriptors, and this theorem shows that for acyclic molecular graphs the determinant and signature of the distance matrix carry no information about branching. It originated in the loop-switching addressing problem, where the number of negative eigenvalues bounds the length of addresses.

## Depends on
None.

## Proof depends on
None.

## Expansion
Order the vertices so that $v_1$ is a root and every $v_i$ with $i\ge 2$ has its parent $p(i)$ earlier in the order. Replacing row $i$ by row $i$ minus row $p(i)$, and likewise for columns, for $i=n,n-1,\dots,2$, is a congruence by a unimodular matrix. Because distances in a tree are additive along paths, the resulting matrix has $(1,1)$ entry $0$, entries $1$ in the rest of the first row and column, $-2$ on the remaining diagonal, and $0$ elsewhere, the key sub-lemma being that $d(a,c)-d(b,c)-d(a,e)+d(b,e)$ is $-2$ when the edges $ab$ and $ce$ coincide (with $a=c$, $b=e$) and $0$ for distinct edges. This bordered matrix has determinant $(-2)^{n-1}(n-1)/2$ by a Schur complement, and Sylvester's law of inertia transfers its inertia, $n-1$ negative eigenvalues from the $-2I$ block plus one positive from the Schur complement $(n-1)/2$, to $D(T)$. Prerequisites include a rooted ordering of a finite tree, the edge-difference distance identity, determinants of bordered block matrices, and Sylvester's law of inertia for real symmetric matrices.

## Sources
- R. L. Graham, H. O. Pollak, On the addressing problem for loop switching, Bell System Technical Journal 50 (1971) 2495-2519. [doi:10.1002/j.1538-7305.1971.tb02618.x](https://doi.org/10.1002/j.1538-7305.1971.tb02618.x)

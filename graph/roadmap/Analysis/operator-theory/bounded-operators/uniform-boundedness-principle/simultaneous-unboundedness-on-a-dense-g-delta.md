# Simultaneous unboundedness for countably many operator families

Let $X$ be a real or complex Banach space. For each $m\ge1$ let $Y_m$ be a normed space over the same field and let $\mathcal T_m$ be a family of bounded linear operators from $X$ to $Y_m$ whose operator norms have no finite upper bound. Then the vectors witnessing unboundedness in **every** family form a dense $G_\delta$ subset of $X$:

$$
\{x\in X:\ \sup_{T\in\mathcal T_m}\|Tx\|=\infty\text{ for every }m\ge1\}.
$$

In particular, for sequences $(T_{m,n})_{n\ge1}$ and positive rates $r_{m,n}$, if each row has unbounded $\|T_{m,n}\|/r_{m,n}$ then a dense $G_\delta$ of vectors satisfies $\limsup_{n\to\infty}\|T_{m,n}x\|/r_{m,n}=\infty$ for every $m$. There need not be a common subsequence of indices for different rows. The countability condition is on the collection of families, not on the operators within any one family, and it cannot in general be removed.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md): boundedness and the operator norm are taken for each map individually. The target need not be complete and may depend on the row.

## Proof depends on

- [Baire category theorem for completely pseudometrizable spaces](../../../../Topology/general-topology/baire-category-theorem.md): for $m,k\ge1$ set $U_{m,k}=\bigcup_{T\in\mathcal T_m}\{x:\|Tx\|>k\}$. Each is open by continuity. If it missed a ball $B(x_0,r)$, then $\|Tx\|\le k$ for every $T$ in the row and every $x$ in the ball. For each $\|v\|\le1$ test $x_0\pm(r/2)v$ and subtract: $r\|Tv\|\le2k$. This contradicts unboundedness of the row norms. Thus all these open sets are dense, and the claimed set is exactly their countable intersection. For the rate statement apply the result to $r_{m,n}^{-1}T_{m,n}$; removing any finite prefix leaves an unbounded set of values. For example, on $\mathbb R$ let one row multiply by $n$ at even indices and by zero otherwise, and the other do the same at odd indices. At every nonzero vector each row is unbounded, but the two values cannot diverge along the same subsequence.
- [Uniform boundedness principle (Banach–Steinhaus theorem)](uniform-boundedness-principle.md): for one family the usual contrapositive produces a witness; what the countable-intersection argument adds is a dense common set of witnesses. For the uncountable obstruction, index families by all lines $L$ through the origin in $\mathbb R^2$ and let $\mathcal T_L=\{n P_{L^\perp}:n\ge1\}$, with $P_{L^\perp}$ orthogonal projection. Each family has unbounded norms, but it vanishes on its indexing line. Every vector belongs to at least one such line.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=51), AMS Graduate Studies in Mathematics 157 (2014), §0.7, Corollary 0.43 and Theorem 0.44 with its proof, printed p. 39. The proof uses closed level sets and a ball to bound one operator family. The simultaneous dense-set formulation, the rate version, and the examples distinguishing the two indices are deductions from that argument.

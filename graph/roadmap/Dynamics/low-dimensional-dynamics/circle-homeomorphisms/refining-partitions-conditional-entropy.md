# Conditional entropy vanishes along refining generating partitions

Let $(X,\mathcal F,\mu)$ be a probability space and let $(D_k)_{k\ge 0}$ be a sequence of finite measurable partitions, indexed by the nonnegative integers. Each partition consists of pairwise disjoint nonempty measurable cells covering $X$; cells of measure zero are allowed. Suppose each cell of $D_{k+1}$ lies in a cell of $D_k$ and the cells of all the $D_k$ together generate $\mathcal F$ as a sigma-algebra. For any finite measurable partition $Q$ of $X$, let $H_\mu(Q\mid D_k)$ be the conditional entropy, in natural logarithms, of the $Q$-cell containing a point sampled from $\mu$, given its $D_k$-cell. Then $\lim_{k\to\infty}H_\mu(Q\mid D_k)=0$.

## Depends on

- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Approximation in measure by a generating algebra](generating-algebra-measure-approximation.md)

## Sources

- Yves Benoist and Frédéric Paulin, "Systèmes dynamiques élémentaires", École normale supérieure lecture notes (courses 2000–2003; PDF SHA-256 prefix edd667791e6dd12d), §9.2, Proposition 9.7, pp. 87–88. https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf

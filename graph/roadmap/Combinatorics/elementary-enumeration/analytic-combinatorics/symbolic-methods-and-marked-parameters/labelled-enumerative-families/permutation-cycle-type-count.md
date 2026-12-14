# Number of permutations with a prescribed cycle type

Let $n\ge0$ and let $(k_j)_{j\ge1}$ be nonnegative integers, all but finitely many zero, with $\sum_{j}jk_j=n$. The number of permutations of $[n]$ with exactly $k_j$ cycles of length $j$ for every $j\ge1$, fixed points counted as cycles of length $1$ (so $k_1$ is the number of fixed points), is

$$\frac{n!}{\prod_{j\ge1}k_j!\,j^{k_j}}.$$

For $n=0$ the product is empty and the count is $1$, the empty permutation.

## Depends on

- [Full cycle type of a permutation of a finite set, fixed points included](../../../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md)

## Proof depends on

- [Permutation series marked by all cycle lengths](permutation-series-marked-by-all-cycle-lengths.md)
- [Formal exponential turns sums into products](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-add.md)
- Take the coefficient of $z^n\prod_ju_j^{k_j}$ on both sides of the identity of the complete series. On the left the monomial $\prod_ju_j^{m_j(\sigma)}$ occurs, with the factor $z^n/n!$, exactly for the permutations $\sigma$ of $[n]$ of type $(k_j)$, so the coefficient is the required count divided by $n!$.
- On the right, $\exp\bigl(\sum_ju_jz^j/j\bigr)=\prod_j\exp(u_jz^j/j)$, where modulo $z^{n+1}$ only the factors with $j\le n$ matter, and $\exp(u_jz^j/j)=\sum_{k\ge0}u_j^kz^{jk}/(j^kk!)$. The monomial $\prod_ju_j^{k_j}$ arises only by taking the term $k=k_j$ in each factor, with $z$-degree $\sum_jjk_j$, so the coefficient is $\prod_j1/(k_j!\,j^{k_j})$ when $\sum_jjk_j=n$.
- Equating the two coefficients gives the count. If $\sum_jjk_j\ne n$ no permutation of $[n]$ has this type, and the coefficient on the right is zero as well.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.6, Eq. (40) and the sentence before it, p. 188 (a result originally due to Cauchy, read off the product form of Eq. (39))](https://ac.cs.princeton.edu/home/AC.pdf).

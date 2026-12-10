# Compactly supported distributions and finite order

For a nonempty open set $U \subseteq \mathbb{R}^n$ ($n \ge 1$), the space $\mathcal{E}'(U)$ consists of all distributions $u \in \mathcal{D}'(U)$ whose distributional support $\operatorname{supp}(u)$ is a compact subset of $U$.

Let $C^\infty(U)$ carry the Fréchet topology defined by the seminorms

$$
p_{K,m}(\varphi) = \sup_{x \in K} \sum_{|\alpha| \le m} |\partial^\alpha \varphi(x)|
$$

for compact subsets $K \subseteq U$ and integers $m \ge 0$. Every $u \in \mathcal{E}'(U)$ extends uniquely to a continuous linear functional on $C^\infty(U)$ by setting

$$
\langle u, \varphi \rangle = \langle u, \chi \varphi \rangle,
$$

where $\chi \in C_c^\infty(U)$ satisfies $\chi \equiv 1$ on an open neighborhood of $\operatorname{supp}(u)$; the value is independent of the choice of $\chi$. Conversely, the restriction of any continuous linear functional on $C^\infty(U)$ to $C_c^\infty(U)$ lies in $\mathcal{E}'(U)$.

Furthermore, every $u \in \mathcal{E}'(U)$ has finite order: for any compact neighborhood $K \subseteq U$ of $\operatorname{supp}(u)$ there exist an integer $k \ge 0$ and a constant $C \ge 0$ such that

$$
|\langle u, \varphi \rangle| \le C \sum_{|\alpha| \le k} \sup_{x \in K} |\partial^\alpha \varphi(x)|
$$

for all $\varphi \in C^\infty(U)$.

## Depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Proof depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Section 2.3 and Theorem 2.3.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).

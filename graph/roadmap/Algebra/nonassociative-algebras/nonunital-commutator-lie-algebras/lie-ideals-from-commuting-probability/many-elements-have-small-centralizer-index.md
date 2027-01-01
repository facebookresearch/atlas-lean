# Many elements have small centralizer index

**Lemma (Shumyatsky–Vannacci, proof of Theorem 1.1, p. 3).** Let $L$ be a finite Lie ring and let $\varepsilon$ be the fraction of ordered pairs in $L\times L$ whose bracket is zero. For $x\in L$, write $C_L(x)=\{y\in L:[y,x]=0\}$ and let $[L:C_L(x)]$ denote its additive index. Then the set

$$
X=\{x\in L:[L:C_L(x)]\le 2/\varepsilon\}
$$

has size $|X|>(\varepsilon/2)|L|$.

**Proof.** Counting zero-bracket pairs by their second entry gives $\varepsilon|L|^2=\sum_{x\in L}|C_L(x)|$. For $x\in X$, the centralizer has at most $|L|$ elements. Outside $X$, its size is less than $(\varepsilon/2)|L|$ by the index formula. Dividing the resulting bound by $|L|$ gives

$$
\varepsilon|L|\le |X|+(\varepsilon/2)(|L|-|X|).
$$

Since $0\in X$ and $\varepsilon>0$, the right side is strictly less than $|X|+(\varepsilon/2)|L|$, which gives the result.

## Depends on

- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md) relates the additive index of a centralizer to its size.

## Sources

- Pavel Shumyatsky and Matteo Vannacci, *Commuting and product-zero probability in finite rings*, *International Journal of Algebra and Computation* **34** (2024), no. 2, 201–206. DOI: `10.1142/S0218196724500061`; Zbl 1545.16020. [arXiv:2307.12633v1](https://arxiv.org/pdf/2307.12633v1), pp. 1–2 for probability and additive index conventions, and p. 3, proof of Theorem 1.1, for the definition and density estimate for $X$.

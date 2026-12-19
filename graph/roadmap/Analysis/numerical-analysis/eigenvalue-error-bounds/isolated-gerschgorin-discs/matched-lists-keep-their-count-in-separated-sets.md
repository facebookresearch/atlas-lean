# Matched lists keep their count in each of two separated sets

Let $U$ and $V$ be subsets of $\mathbb C$ and let $\varepsilon>0$ be such that $|x-y|>2\varepsilon$ for all $x\in U$ and $y\in V$. Let $n\ge0$, and let $\lambda_1,\ldots,\lambda_n$ and $\mu_1,\ldots,\mu_n$ be complex numbers, each lying in $U\cup V$. If there is a permutation $\pi$ of $\{1,\ldots,n\}$ with $|\lambda_j-\mu_{\pi(j)}|<\varepsilon$ for every $j$, then the two lists have the same number of entries in $U$, counted with repetition:

$$\#\{j: \lambda_j\in U\}=\#\{j: \mu_j\in U\},$$

and likewise the same number of entries in $V$. The hypothesis on $U$ and $V$ makes them disjoint, and it holds vacuously when $U$ or $V$ is empty; for $n=0$ both counts are $0$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Eigenvalue multisets depend continuously on the matrix](../eigenvalue-multisets-depend-continuously-on-the-matrix.md): the matching of eigenvalue lists by a permutation to which this applies.

## Sources

- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §4, proof of Proposition 6, pp. 623–624: the choice of $\varepsilon>0$ with $|x-y|>2\varepsilon$ for points of two disjoint Gerschgorin regions, and the step that eigenvalues matched within $\varepsilon$ to the eigenvalues in one region lie in that region, so that each region keeps its number of eigenvalues.

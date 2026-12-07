# Similarity of associated Markov matrices

This page concerns the Markov matrices obtained by normalizing a population matrix with its dominant eigenvalue and Perron eigenvector, and asks how those of a Lefkovitch matrix and of its pseudo-Leslie matrix are related, and when the latter is stochastic.

A Lefkovitch matrix $\mathcal L$ is an $n\times n$ matrix with fertilities $f_1,\dots,f_n$ in the first row ($f_n > 0$), transition rates $b_1,\dots,b_{n-1} > 0$ on the subdiagonal, stasis rates $c_1,\dots,c_{n-1}$ on the diagonal below the first row, and zeros elsewhere. For $1 \le i \le n$ and $p \ge 0$ let

$$\Gamma_i^p = \begin{cases} (-1)^p\displaystyle\sum_{n-1 \ge i_p > \cdots > i_1 \ge i} c_{i_1}\cdots c_{i_p}, & 0 < p \le n-i,\\ 1, & p = 0,\\ 0, & p > n-i,\end{cases} \qquad \Lambda_i^j = \prod_{k=i}^{j} b_k\ \ (i \le j),\quad \Lambda_i^{i-1} = 1.$$

Let $S$ be the upper unitriangular matrix with $s_{i,j} = \Gamma_i^{j-i}/\Lambda_i^{j-1}$ for $j \ge i$. By [Pseudo-Leslie similarity of Lefkovitch matrices](pseudo-leslie-similarity-of-lefkovitch-matrices.md), $L = S^{-1}\mathcal LS$ is the **pseudo-Leslie** matrix with subdiagonal $b_1,\dots,b_{n-1}$, zeros below the first row elsewhere, and first row

$$\phi_j = -\frac{\Gamma_1^{j}}{\Lambda_1^{j-1}} + \sum_{k=1}^{j}\frac{\Gamma_k^{j-k}}{\Lambda_k^{j-1}}\,f_k, \qquad j = 1,\dots,n,$$

whose entries may be negative; $\mathcal L$ and $L$ share the dominant eigenvalue $\lambda$.

**Markov matrices.** For a population matrix $A$ with dominant eigenvalue $\lambda$ and positive right Perron eigenvector $\mathbf u$, let $P^A$ have entries $p^A_{ij} = a_{ij}u_j/(\lambda u_i)$; every row of $P^A$ sums to $1$. A matrix is stochastic when its entries are non-negative and each row sums to $1$.

**Proposition.** Assume, as the source does, that $\mathcal L$ is irreducible and that the right and left eigenvectors of the pseudo-Leslie matrix $L = S^{-1}\mathcal LS$ for $\lambda$ are positive. Then $P^{\mathcal L}$ (a stochastic matrix) and $P^{L}$ (a real matrix with unit row sums, stochastic exactly when the first row $\phi_1,\dots,\phi_n$ of $L$ is non-negative) are similar.

The source assumes "3. L, not necessarily non-negative, has right and left eigenvectors, respectively u and v, associated to λ with all entries positive" and prints Proposition 4 as "P𝓛 and PL are similar if 𝓛 and L are similar"; this page adds that $P^L$ need not be stochastic, because positivity of $\mathbf u$ and $\mathbf v$ does not make the first row of $L$ non-negative. For $n = 3$, $f = (0.1, 0.6, 1.8)$, $b = (0.3, 0.9)$ and $c = (0.3, 0.95)$ (so $\mathcal L$ is irreducible), $\phi = (1.35, -0.76667, 1.27222)$, $\lambda \approx 1.36575$, $\mathbf u = (1, 0.21966, 0.14475)$ and $\mathbf v = (1, 0.05250, 0.93152)$ are positive, yet $p^L_{12} = \phi_2u_2/\lambda \approx -0.123$.

## Depends on

- [Leslie matrix](../../../../leslie-matrix-model/leslie-matrix.md)
- [Pseudo-Leslie similarity of Lefkovitch matrices](pseudo-leslie-similarity-of-lefkovitch-matrices.md)

## Proof depends on

- [Pseudo-Leslie similarity of Lefkovitch matrices](pseudo-leslie-similarity-of-lefkovitch-matrices.md)

## Expansion

The Markov chains $P^A$ describe ancestry of individuals backward along the stable stage distribution; similarity preserves their spectrum.

## Sources

- João F. Alves, Henrique M. Oliveira, "Similarity of general population matrices and pseudo-Leslie matrices", arXiv (2015). Section 3, Proposition 4 (under the standing assumptions 1–3, with Remark 7). <https://doi.org/10.48550/arXiv.1503.06308>. Published version: Applied Mathematics & Information Sciences 9(5) (2015), 2239–2244, <https://doi.org/10.12785/amis/090504>; locators above refer to the arXiv version.

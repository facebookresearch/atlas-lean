# Population entropy is not a similarity invariant

This page concerns the population (Kolmogorov–Sinai) entropy of the Markov matrix attached to a population matrix, and asks whether a Lefkovitch matrix and its similar pseudo-Leslie matrix, which grow at the same rate, must have the same stationary distribution and the same entropy.

A Lefkovitch matrix $\mathcal L$ is an $n\times n$ matrix with fertilities $f_1,\dots,f_n$ in the first row ($f_n > 0$), transition rates $b_1,\dots,b_{n-1} > 0$ on the subdiagonal, stasis rates $c_1,\dots,c_{n-1}$ on the diagonal below the first row, and zeros elsewhere. Its pseudo-Leslie matrix is $L = S^{-1}\mathcal LS$, with $S$ the upper unitriangular matrix of [Pseudo-Leslie similarity of Lefkovitch matrices](pseudo-leslie-similarity-of-lefkovitch-matrices.md); $L$ has the Leslie shape (first row $\phi_1,\dots,\phi_n$, possibly negative, subdiagonal $b_1,\dots,b_{n-1}$, zeros elsewhere), and $\mathcal L$ and $L$ share the dominant eigenvalue $\lambda$. For $n = 2$ the construction gives $S = \begin{pmatrix}1 & -c_1/b_1\\ 0 & 1\end{pmatrix}$ and $L = \begin{pmatrix}f_1 + c_1 & f_2 - c_1f_1/b_1\\ b_1 & 0\end{pmatrix}$.

For a population matrix $A$ with dominant eigenvalue $\lambda$ and positive right Perron eigenvector $\mathbf u$, let $P^A$ have entries $p^A_{ij} = a_{ij}u_j/(\lambda u_i)$; every row of $P^A$ sums to $1$. When $P^A$ is stochastic (non-negative entries), its stationary distribution is the row vector $\pi^A = (\pi^A_1,\dots,\pi^A_n)$ with non-negative entries summing to $1$ and $\pi^A P^A = \pi^A$, and its population (Kolmogorov–Sinai) entropy is $H_A = -\sum_{i,j}\pi^A_i p^A_{ij}\log p^A_{ij}$, where $\log$ is the natural logarithm and terms with $p^A_{ij} = 0$ count as $0$. So $\pi^{\mathcal L}$ and $H_{\mathcal L}$ are the stationary distribution and the entropy of $P^{\mathcal L}$ (the case $A = \mathcal L$), and $\pi^L$ and $H_L$ are those of $P^L$ (the case $A = L$).

**Proposition.** For a Lefkovitch matrix $\mathcal L$ and its pseudo-Leslie matrix $L = S^{-1}\mathcal LS$, consider the Markov matrices $P^{\mathcal L}$ and $P^L$. When both are stochastic, their stationary distributions can differ, and so can the population (Kolmogorov–Sinai) entropies $H_A = -\sum_{i,j}\pi_i p^A_{ij}\log p^A_{ij}$, even though the growth rate $\lambda$ is the same: for $\mathcal L = \begin{pmatrix}1 & 3\\ 0.4 & 0.55\end{pmatrix}$, with $S = \begin{pmatrix}1 & -1.375\\ 0 & 1\end{pmatrix}$ and the (non-negative) $L = \begin{pmatrix}1.55 & 1.625\\ 0.4 & 0\end{pmatrix}$, both with $\lambda \approx 1.89331$, one has $P^{\mathcal L} = \begin{pmatrix}0.528175 & 0.471825\\ 0.709504 & 0.290496\end{pmatrix}$, $\pi^{\mathcal L} = (0.600598, 0.399402)$ and $H_{\mathcal L} \approx 0.656027$, while $P^L = \begin{pmatrix}0.818671 & 0.181329\\ 1 & 0\end{pmatrix}$, $\pi^L = (0.846504, 0.153496)$ and $H_L \approx 0.400738$.

## Depends on

- [Leslie matrix](../../../../leslie-matrix-model/leslie-matrix.md)
- [Pseudo-Leslie similarity of Lefkovitch matrices](pseudo-leslie-similarity-of-lefkovitch-matrices.md)

## Proof depends on

- [Pseudo-Leslie similarity of Lefkovitch matrices](pseudo-leslie-similarity-of-lefkovitch-matrices.md)

## Expansion

Similarity preserves the spectrum of the Markov matrices $P^A$ but not their entropy, so entropy-based life-history comparisons depend on the stage parametrization.

## Sources

- João F. Alves, Henrique M. Oliveira, "Similarity of general population matrices and pseudo-Leslie matrices", arXiv (2015). Section 3, Example 3. <https://doi.org/10.48550/arXiv.1503.06308>. Published version: Applied Mathematics & Information Sciences 9(5) (2015), 2239–2244, <https://doi.org/10.12785/amis/090504>; locators above refer to the arXiv version.

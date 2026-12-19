# Fano bound for the local Stiefel embedding

**Lemma (Vu–Lei, Lemma 4.1).** Let $1\le k\le d<p$, $N\ge2$, and $0\le\varepsilon\le1$. Suppose $J_1,\ldots,J_N$ are real $(p-d)\times k$ matrices with orthonormal columns and $\|J_i-J_j\|_F\ge\delta$ for every $i\ne j$, where $\delta\ge0$ and $\|\cdot\|_F$ is the Frobenius norm. Form the matrices

$$
A_i=\begin{pmatrix}
\sqrt{1-\varepsilon^2}\,I_k & 0 \\
0 & I_{d-k} \\
\varepsilon J_i & 0
\end{pmatrix},
$$

where $I_m$ is the $m\times m$ identity, the zero blocks have the corresponding sizes, and the middle row block and second column block are omitted when $k=d$. Write $E_i=\operatorname{col}(A_i)$ for the column space of $A_i$. For $b>0$, let $P_i$ be the law of $n$ independent observations from $N(0,I_p+bA_iA_i^\top)$, and put $\sigma^2=(1+b)/b^2$.

For every estimator $\widehat E$ taking values in the $d$-dimensional subspaces of $\mathbb R^p$,

$$
\max_{1\le i\le N}\mathbb E_{P_i}\|\sin\Theta(\widehat E,E_i)\|_F
\ge\frac{\varepsilon\sqrt{1-\varepsilon^2}\,\delta}{2}
\left(1-\frac{4nk\varepsilon^2/\sigma^2+\log 2}{\log N}\right).
$$

Here $\sin\Theta$ is the diagonal matrix of the sines of the principal angles between the two subspaces. The left side is the expected distance, not the expected squared distance.

## Sources

- V. Q. Vu and J. Lei, *Minimax sparse principal subspace estimation in high dimensions*, Annals of Statistics 41(6) (2013), §2.3, definition of canonical angles and equation (2.6), p. 2911; §4.1, equations (4.1)–(4.2) and Lemma 4.1, p. 2919. <https://doi.org/10.1214/13-AOS1151>

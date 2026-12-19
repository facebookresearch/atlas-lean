# Row-sparse empirical principal subspace estimator

**Definition (Vu–Lei, §2.4, equations (2.7)–(2.8)).** Let $X_1,\ldots,X_n\in\mathbb R^p$ be observations with sample mean $\bar X$, and let $1\le d<p$. For $0\le q<2$ and $d\le R_q\le d^{q/2}p^{1-q/2}$, a $d$-dimensional subspace $G$ is feasible if it has an orthonormal basis matrix $U\in\mathbb R^{p\times d}$ with $\sum_{j=1}^p\|U_{j*}\|_2^q\le R_q$ when $q>0$, or at most $R_0$ nonzero rows when $q=0$. Here $U_{j*}$ is row $j$ of $U$.

The estimator is any feasible $G$ minimizing

$$
\frac1n\sum_{i=1}^n\|(I_p-\Pi_G)(X_i-\bar X)\|_2^2,
$$

where $\Pi_G$ is the orthogonal projector onto $G$ and $I_p$ is the identity. Equivalently, with $S_n=n^{-1}\sum_{i=1}^n(X_i-\bar X)(X_i-\bar X)^\top$, take the column space of a global maximizer of $\operatorname{tr}(S_nUU^\top)$ over the orthonormal matrices satisfying the same row constraint. Here $\operatorname{tr}$ denotes the trace.

## Sources

- V. Q. Vu and J. Lei, *Minimax sparse principal subspace estimation in high dimensions*, Annals of Statistics 41(6) (2013), §2.1, definition of row-sparse subspaces, p. 2909; §2.4, equations (2.7)–(2.8), p. 2912. <https://doi.org/10.1214/13-AOS1151>

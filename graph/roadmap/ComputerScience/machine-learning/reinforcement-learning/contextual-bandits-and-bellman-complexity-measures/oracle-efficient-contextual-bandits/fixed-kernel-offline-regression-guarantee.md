# Fixed-kernel offline regression guarantee

**Definition (Simchi-Levi and Xu, §3, Assumption 2).** Let $D$ be a joint distribution of a context $X$ in a space $\mathcal X$ and a reward vector $R$ in $[0,1]^{\mathcal A}$, where $\mathcal A$ is a finite action set. Let $D_X$ be the context marginal of $D$, and suppose the predictor class $\mathcal F$ contains the conditional mean $f^*(x,a)=\mathbb E[R(a)\mid X=x]$.

Fix any action-selection kernel $p$, which assigns a distribution $p(\cdot\mid x)$ on $\mathcal A$ to each context $x$. For a positive integer $n$, form $n$ independent, identically distributed training triples $(X_i,A_i,R_i(A_i))$ by drawing $(X_i,R_i)$ from $D$ and sampling $A_i$ from $p(\cdot\mid X_i)$ using only the context. An offline regression oracle for $\mathcal F$ uses these triples to produce a predictor $\hat f:\mathcal X\times\mathcal A\to\mathbb R$, which need not belong to $\mathcal F$.

The oracle meets the fixed-kernel guarantee with error bound $b$ if, for every positive integer $n$, every failure probability $\delta\in(0,1)$, and every action-selection kernel $p$, the returned predictor satisfies the following inequality with probability at least $1-\delta$:

$$
\mathbb E_{X\sim D_X,\,A\sim p(\cdot\mid X)}\bigl[(\hat f(X,A)-f^*(X,A))^2\bigr]\le b(n,\delta).
$$

The expectation holds the fitted predictor fixed and evaluates it on a fresh context-action pair drawn using the same kernel as the training sample.

## Sources

- D. Simchi-Levi and Y. Xu, *Bypassing the monster: a faster and simpler optimal algorithm for contextual bandits under realizability*, Mathematics of Operations Research 47(3), 1904–1931, 2022. In arXiv:2003.12699v5, see §1.5 (p. 11) for action-selection kernels and §3, Assumption 2 (p. 16), for the offline regression oracle and its error guarantee. <https://doi.org/10.1287/moor.2021.1193>

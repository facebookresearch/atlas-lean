# Two-layer network risk after a Mahalanobis weighting

Take integers $D,K\ge1$ and $\gamma>0$. Let $\sigma:\mathbb R\to[-1,1]$ be smooth, strictly monotone and $\gamma$-Lipschitz, with $\sigma(0)=0$.
The class $\mathcal H_\sigma$ consists of functions on $\mathbb R^D$ of the form

$$
h(x)=\sum_{i=1}^K w_i\sigma(v_i\cdot x),\qquad
w\in\mathbb R^K,\quad v_i\in\mathbb R^D,\quad
\|w\|_1\le1,\quad \|v_i\|_1\le1\ \ (1\le i\le K),
$$

where $\|\cdot\|_1$ sums absolute values.
For a distribution $P$ on $\mathbb R^D\times\{0,1\}$, let $(X,Y)\sim P$ and let $(X_i,Y_i)_{i=1}^m$ be $m\ge1$ independent draws from $P$.
For $M\in\mathcal M$ and a real loss $\phi^\lambda$ on scores in $[-1,1]$ and binary labels, $\lambda$-Lipschitz in the score for $\lambda\ge0$, the risks are

$$
\begin{aligned}
R_{\sigma,\phi}(M)&=\inf_{h\in\mathcal H_\sigma}\mathbb E\,\phi^\lambda(h(MX),Y),\\
\widehat R_{\sigma,\phi}(M)&=\inf_{h\in\mathcal H_\sigma}\frac1m\sum_{i=1}^m\phi^\lambda(h(MX_i),Y_i).
\end{aligned}
$$

## Depends on

- [Mahalanobis weightings of unit spectral norm](mahalanobis-weighting-metrics.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

None.

## Sources

- N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance Metrics*](https://proceedings.neurips.cc/paper_files/paper/2015/file/81c8727c62e800be708dbf37c4695dff-Paper.pdf), Advances in Neural Information Processing Systems 28 (2015), §4.2, p. 5 (network and population risk), and Lemma 6, p. 6 (sample risk), with the empirical convention of §3, p. 3.

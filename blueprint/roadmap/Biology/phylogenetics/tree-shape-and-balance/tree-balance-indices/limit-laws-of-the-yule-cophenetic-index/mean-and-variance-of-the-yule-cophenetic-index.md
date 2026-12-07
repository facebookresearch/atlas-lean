# Mean and variance of the Yule cophenetic index

This page concerns the first two moments of the continuous cophenetic index of a Yule tree with $n$ tips. It also asks how the mean changes when the edge leading to the root is left out.

Let $\mathcal{T}_n$ be a Yule (pure-birth) tree with speciation rate $\lambda=1$, conditioned on $n$ contemporary tips and including the root edge from the origin. For tips $i\ne j$ let $\phi^{(n)}_{ij}$ be the time from the origin to the most recent common ancestor of $i$ and $j$, and define the **continuous cophenetic index**

$$\Phi^{(n)} = \sum_{1\le i<j\le n}\phi^{(n)}_{ij}.$$

Let $T_1$ be the length of the root edge, from the origin to the root. Let $\Phi^{(n)}_{\mathrm{NRE}}$ be the continuous cophenetic index of the same tree without the root edge, so each pairwise time is measured from the root instead of the origin. Let $H_{n,1}=\sum_{k=1}^n 1/k$ be the $n$-th harmonic number.

**Theorem.** With $H_{n,1}=\sum_{k=1}^n 1/k$,

$$\mathbb{E}\bigl[\Phi^{(n)}\bigr] = \binom{n}{2}\frac{2\,(n-H_{n,1})}{n-1}\sim n^2, \qquad \mathrm{Var}\bigl[\Phi^{(n)}\bigr]\sim\frac{2\pi^2-9}{36}\,n^4,$$

and removing the root edge subtracts $\binom{n}{2}$ from the mean, since $\Phi^{(n)}=\Phi^{(n)}_{\mathrm{NRE}}+\binom{n}{2}T_1$ with $T_1\sim\mathrm{Exp}(1)$.

## Sources

- K. Bartoszek, *Exact and approximate limit behaviour of the Yule tree's cophenetic index*, arXiv:1703.08954 (Theorem 2.12). <https://doi.org/10.48550/arXiv.1703.08954> Published version: Mathematical Biosciences 303:26-45, 2018, <https://doi.org/10.1016/j.mbs.2018.05.005>.

# Consistent difference-of-frequencies estimator

This page is about a simple estimator of the root sequence of a star tree with unknown edge lengths under the proportional model. The estimator is built from tip state frequencies, not from the likelihood. The page asks whether it recovers the root sequence when the number of sites grows slowly with the number of leaves.

**Setting.** A star tree has $n$ leaves attached directly to the root by edges of unknown lengths $t_1,\dots,t_n$. At each leaf one observes $N$ sites, which evolve independently from the root sequence $\rho^*=(\rho_1^*,\dots,\rho_N^*)\in\{1,\dots,c\}^N$, where $c$ is the number of possible states, under the **proportional (Felsenstein-81-type) model**

$$P_{ij}(s)=\pi_j(1-s)+\mathbf 1_{\{i=j\}}s,\qquad s=e^{-\mu t}\in(0,1],$$

with known stationary distribution $\pi>0$. Write $s_k=e^{-\mu t_k}$ for the edge to leaf $k$, and $\bar s=\frac1n\sum_ks_k$.

**Difference-of-frequencies estimator.** Let $y_{kl}$ be the state at site $l$ of leaf $k$. Let $\hat\pi_{jl}=\frac1n\sum_k\mathbf 1\{y_{kl}=j\}$ and $V(j,l)=\hat\pi_{jl}-\frac1{N-1}\sum_{v\ne l}\hat\pi_{jv}$. Set $\rho_l^{(D)}=\arg\max_jV(j,l)$ and $\rho^{(D)}=(\rho_1^{(D)},\dots,\rho_N^{(D)})$.

**Theorem.** Let $n\to\infty$, with $N$ allowed to grow. If $\liminf\bar s>0$, $N=o(\sqrt{n/\log n})$ and $\rho^*$ has at least two distinct states, then $\mathbb P(\rho^{(D)}=\rho^*)\to1$.

## Expansion

Under the proportional model $\mathbb E[\hat\pi_{jl}]=\pi_j-\pi_j\bar s+\mathbf 1\{\rho_l^*=j\}\bar s$, so the tip frequencies at each site are a mixture of the stationary distribution and a point mass at the ancestral state. The estimator $\rho^{(D)}$ subtracts the average frequency over the other sites to cancel the unknown $\bar s$.

The source writes the growth condition as $N=O(\sqrt{n/\log n})$. Its proof bounds $\mathbb P(\rho^{(D)}\ne\rho^*)$ by $cN\exp\{-n\bar s^2/(4N^2)\}$, and this bound tends to 0 when $N=o(\sqrt{n/\log n})$. It does not tend to 0 for every constant in the $O$ form, and complete recovery can fail when $N$ is a large constant multiple of $\sqrt{n/\log n}$.

## Sources

- Lam Si Tung Ho, Edward Susko, "Ancestral state reconstruction with large numbers of sequences and edge-length estimation", arXiv:2104.00151 (2021), Section 3, Theorem 4 and its proof, <https://doi.org/10.48550/arXiv.2104.00151>.

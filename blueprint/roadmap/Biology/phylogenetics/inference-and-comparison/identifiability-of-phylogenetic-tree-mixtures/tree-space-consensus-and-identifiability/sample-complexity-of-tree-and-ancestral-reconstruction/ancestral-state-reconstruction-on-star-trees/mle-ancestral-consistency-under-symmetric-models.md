# MLE ancestral consistency under symmetric models

This page is about maximum likelihood reconstruction of the root sequence of a star tree with unknown edge lengths, when the proportional model has a uniform stationary distribution. It asks whether the estimator recovers the true root sequence as the number of leaves grows.

**Setting.** A star tree has $n$ leaves attached directly to the root by edges of unknown lengths $t_1,\dots,t_n$. At each leaf one observes $N$ sites, which evolve independently from the root sequence $\rho^*=(\rho_1^*,\dots,\rho_N^*)\in\{1,\dots,c\}^N$, where $c$ is the number of possible states, under the **proportional (Felsenstein-81-type) model**

$$P_{ij}(s)=\pi_j(1-s)+\mathbf 1_{\{i=j\}}s,\qquad s=e^{-\mu t}\in(0,1],$$

with known stationary distribution $\pi>0$. Write $s_k=e^{-\mu t_k}$ for the edge to leaf $k$. Assume $\liminf_n\bar s>0$, where $\bar s=\frac1n\sum_ks_k$; for example, this holds for i.i.d. edge lengths with finite mean. Let $y_k=(y_{k1},\dots,y_{kN})$ be the sequence at leaf $k$ and $P_{\rho y_k}(s_k)=\prod_lP_{\rho_ly_{kl}}(s_k)$. The maximum likelihood estimator $\hat\rho$ maximizes the likelihood jointly over the root sequence and the edge parameters (edge lengths profiled out):

$$\hat\rho=\arg\max_\rho\max_s\sum_{k=1}^n\log P_{\rho y_k}(s_k).$$

**Theorem.** Let $n\to\infty$ with $N$ fixed, for symmetric models. If $\pi_1=\dots=\pi_c=1/c$, then $\mathbb P(\hat\rho=\rho^*)\to1$.

## Sources

- Lam Si Tung Ho, Edward Susko, "Ancestral state reconstruction with large numbers of sequences and edge-length estimation", arXiv:2104.00151 (2021), Section 3, Theorem 2, <https://doi.org/10.48550/arXiv.2104.00151>.

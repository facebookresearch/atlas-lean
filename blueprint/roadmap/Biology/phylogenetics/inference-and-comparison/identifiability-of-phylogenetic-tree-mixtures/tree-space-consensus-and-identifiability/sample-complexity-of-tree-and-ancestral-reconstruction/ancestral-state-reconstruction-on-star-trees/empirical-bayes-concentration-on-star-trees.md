# Empirical Bayes concentration on star trees

This page is about the two-step empirical Bayes reconstruction of the root sequence of a star tree with unknown edge lengths. That estimator first estimates the edge parameters. The page asks where the estimator settles as the number of leaves grows.

**Setting.** A star tree has $n$ leaves attached directly to the root by edges of unknown lengths $t_1,\dots,t_n$. At each leaf one observes $N$ sites, which evolve independently from the root sequence $\rho^*=(\rho_1^*,\dots,\rho_N^*)\in\{1,\dots,c\}^N$, where $c$ is the number of possible states, under the **proportional (Felsenstein-81-type) model**

$$P_{ij}(s)=\pi_j(1-s)+\mathbf 1_{\{i=j\}}s,\qquad s=e^{-\mu t}\in(0,1],$$

with known stationary distribution $\pi>0$. Write $s_k=e^{-\mu t_k}$ for the edge to leaf $k$. Assume $\liminf_n\bar s>0$, where $\bar s=\frac1n\sum_ks_k$; for example, this holds for i.i.d. edge lengths with finite mean. Let $y_k=(y_{k1},\dots,y_{kN})$ be the sequence at leaf $k$, $P_\pi(\rho)=\prod_l\pi_{\rho_l}$ and $P_{\rho y_k}(s_k)=\prod_lP_{\rho_ly_{kl}}(s_k)$. The empirical Bayes estimator $\hat\rho_B$ estimates the edge parameters first and then the ancestral states conditional on these estimates:

$$\hat s=\arg\max_s\sum_\rho P_\pi(\rho)\prod_kP_{\rho y_k}(s_k),\qquad \hat\rho_B=\arg\max_\rho P_\pi(\rho)\prod_kP_{\rho y_k}(\hat s_k).$$

An estimator is consistent if the probability that it equals $\rho^*$ tends to 1 as $n\to\infty$. It is inconsistent otherwise.

**Limiting averaged likelihood.** For any $y\in\{1,\dots,c\}^N$ write $P_{\rho y}(s)=\prod_lP_{\rho_ly_l}(s)$ and $\hat s(\rho,y)=\arg\max_sP_{\rho y}(s)$. Let $p_{\rho^*y}=\lim_n\frac1n\sum_kP_{\rho^*y}(s_k)>0$, with the limit taken along a convergent subsequence. The limiting averaged likelihood of a root sequence $\rho$ is

$$e(\rho)=\sum_yp_{\rho^*y}\log P_{\rho y}(\hat s(\rho,y)),$$

which is the limit of $\mathbb E[\frac1n\max_s\sum_k\log P_{\rho y_k}(s_k)]$. The set of its maximizers is $\mathcal H$.

**Theorem.** Let $n\to\infty$ with $N$ fixed. The empirical Bayes estimator concentrates on the set $\mathcal H$ of maximizers of the limiting averaged likelihood: $\mathbb P(\hat\rho_B\in\mathcal H)\to1$. It is therefore consistent if $\mathcal H=\{\rho^*\}$ and inconsistent if $\rho^*\notin\mathcal H$; the case $\rho^*\in\mathcal H$ with $|\mathcal H|\ge2$ is not settled.

## Sources

- Lam Si Tung Ho, Edward Susko, "Ancestral state reconstruction with large numbers of sequences and edge-length estimation", arXiv:2104.00151 (2021), Section 3.2, Theorem 1 and the remark after it, <https://doi.org/10.48550/arXiv.2104.00151>.

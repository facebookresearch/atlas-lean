# Zone of MLE inconsistency for a constant root

This page is about maximum likelihood reconstruction of the root sequence of a star tree with unknown edge lengths under a non-uniform proportional model, when every site has the same ancestral state. It asks for which stationary distributions and edge-length regimes the estimator can fail.

**Setting.** A star tree has $n$ leaves attached directly to the root by edges of unknown lengths $t_1,\dots,t_n$. At each leaf one observes $N$ sites, which evolve independently from the root sequence $\rho^*=(\rho_1^*,\dots,\rho_N^*)\in\{1,\dots,c\}^N$, where $c$ is the number of possible states, under the **proportional (Felsenstein-81-type) model**

$$P_{ij}(s)=\pi_j(1-s)+\mathbf 1_{\{i=j\}}s,\qquad s=e^{-\mu t}\in(0,1],$$

with known stationary distribution $\pi>0$. Write $s_k=e^{-\mu t_k}$ for the edge to leaf $k$. Assume $\liminf_n\bar s>0$, where $\bar s=\frac1n\sum_ks_k$, and write $\lim\bar s$ for its limit. Let $y_k=(y_{k1},\dots,y_{kN})$ be the sequence at leaf $k$ and $P_{\rho y_k}(s_k)=\prod_lP_{\rho_ly_{kl}}(s_k)$. The maximum likelihood estimator (MLE) $\hat\rho$ maximizes the likelihood jointly over the root sequence and the edge parameters (edge lengths profiled out):

$$\hat\rho=\arg\max_\rho\max_s\sum_{k=1}^n\log P_{\rho y_k}(s_k).$$

The MLE is inconsistent if $\mathbb P(\hat\rho=\rho^*)$ does not tend to 1 as $n\to\infty$.

**Theorem.** Let $n\to\infty$ with $N$ fixed, and let $r$ be a state. If $\rho^*=(r,\dots,r)$, there exist $\pi$ and $\lim\bar s>0$ for which the MLE is inconsistent. A sufficient condition is $v(\pi_a)>v(\pi_r)$ for some state $a$, where, with $X\sim\mathrm{Bin}(N,p)$ and $\hat p=X/N$,

$$v(p)=\mathbb E\Big[\Big\{\hat p\log\frac{\hat p}{p}+(1-\hat p)\log\frac{1-\hat p}{1-p}\Big\}\mathbf 1\{\hat p>p\}\Big].$$

## Expansion

With unknown edge lengths, the profile likelihood lets each leaf choose its own $s_k$, and in the limit it compares Kullback–Leibler-type gains $v(\pi_j)$ across states. Under asymmetric $\pi$, a rare state can gain more from this per-leaf flexibility than the true common state, so the MLE can converge to the wrong ancestor even as the number of sequences grows. This contradicts the intuition that more taxa always help likelihood reconstruction.

## Sources

- Lam Si Tung Ho, Edward Susko, "Ancestral state reconstruction with large numbers of sequences and edge-length estimation", arXiv:2104.00151 (2021), Section 3, Theorem 3, <https://doi.org/10.48550/arXiv.2104.00151>.

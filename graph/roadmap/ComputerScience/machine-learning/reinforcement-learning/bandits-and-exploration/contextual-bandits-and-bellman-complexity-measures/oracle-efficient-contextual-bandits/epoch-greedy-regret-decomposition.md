# Epoch-greedy regret decomposition

**Theorem (finite-class form).** Let $K\ge1$ be an integer. On a nonempty measurable context space $\mathcal X$, assume the outcomes $(X_t,\mathbf r_t)$, $t=1,2,\ldots$, are i.i.d. in $\mathcal X\times[0,1]^K$. Let $\mathcal H$ be a nonempty finite class of measurable policies into the discrete set $\{1,\ldots,K\}$. Put $R(h)=\mathbb E[r_{t,h(X_t)}]$ and $R_\star=\max_{h\in\mathcal H}R(h)$.

Epoch $1$ starts at round $\tau_1=1$. At round $\tau_\ell$ of epoch $\ell$, draw an arm $A_{\tau_\ell}$ uniformly using fresh randomness independent of the round outcome and the past. Append the triple $Z_\ell=(X_{\tau_\ell},A_{\tau_\ell},r_{\tau_\ell,A_{\tau_\ell}})$ to the ordered exploration sample $W_\ell=(Z_1,\ldots,Z_\ell)$. If $Z_j=(x_j,a_j,y_j)$, take $\widehat h_\ell$ to maximize $\sum_{j=1}^{\ell}K y_j\mathbf 1_{\{h(x_j)=a_j\}}$ over $h\in\mathcal H$, with a fixed tie order. The integer $S_\ell=s_\ell(W_\ell)$ is chosen using a measurable map $s_\ell$ from ordered samples of length $\ell$ to the nonnegative integers. Play $A_t=\widehat h_\ell(X_t)$ for $\tau_\ell<t\le\tau_\ell+S_\ell$, do not add these observations to the exploration sample, and set $\tau_{\ell+1}=\tau_\ell+1+S_\ell$.

Let $G_\ell=R_\star-R(\widehat h_\ell)$ and $\mu_\ell=\mathbb E[S_\ell G_\ell]$, allowing an infinite expectation. For every pair of positive integers $T,L$ and all nonnegative integers $n_1,\ldots,n_L$ satisfying $T\le L+\sum_{\ell=1}^L n_\ell$, one has

$$
T R_\star-\mathbb E\left[\sum_{t=1}^T r_{t,A_t}\right]\le L+\sum_{\ell=1}^L\mu_\ell+T\sum_{\ell=1}^L\Pr(S_\ell<n_\ell).
$$

The product $S_\ell G_\ell$ is averaged jointly; it need not factor for adaptive lengths. [Epoch-greedy regret with sample-dependent exploitation counts](epoch-greedy-regret-by-epochs.md) states the bound for an arbitrary nonempty policy class and real thresholds $n_\ell$.

**Proof outline.** Whether a round starts an epoch is determined before the new context and reward vector are drawn. Conditioning on the past at each start therefore gives a fresh uniform exploration observation with the same law, so the $Z_j$ are i.i.d. even when the lengths depend on them. For each round $t$, let $g_t=R_\star-\mathbb E[r_{t,A_t}\mid\mathcal F_{t-1}]$, where $\mathcal F_{t-1}$ is the history of outcomes and arm randomization through round $t-1$. By construction, on an exploitation round of epoch $\ell$ this equals $G_\ell\ge0$; on an exploration round it is at most one. Expected regret is $\mathbb E[\sum_{t=1}^T g_t]$.

Let $B$ be the event that $S_\ell\ge n_\ell$ for every $1\le\ell\le L$. On $B$ the first $L$ epochs cover round $T$, so $\sum_{t=1}^T g_t\le L+\sum_{\ell=1}^L S_\ell G_\ell$ pathwise. On the complement, use $\sum_{t=1}^T g_t\le T$. Take expectations and apply the union bound to the complement. This comparison does not condition the rewards on future epoch lengths.

## Depends on

- [Uniform exploration reward estimator](epoch-greedy-uniform-reward-estimator.md) — the score used in the empirical maximization.

## Sources

- J. Langford and T. Zhang, *The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*, NeurIPS 2007, Definitions 2.1–2.3 (PDF pp. 2–3), Definition 3.1 (PDF p. 4), and Figure 1 and Theorem 3.1 with its proof (PDF pp. 5–6). [Proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf)

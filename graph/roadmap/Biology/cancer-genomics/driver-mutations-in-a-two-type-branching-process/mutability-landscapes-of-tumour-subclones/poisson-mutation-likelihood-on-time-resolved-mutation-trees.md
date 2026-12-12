# Poisson mutation likelihood on time-resolved mutation trees

**Setting.** A mutation tree $T$ has root $0$ and nodes $0, \dots, n$; node $i$ stands for the mutation creating subclone $i$, has out-degree $d_i$, and its children are the subclones born from $i$. Each subclone $i$ acquires new mutations as a Poisson process with its own rate $\theta_i$ (its **mutability**). Let $t_i$ be the birth time of subclone $i$ ($t_0 = 0$) and $H$ the common sampling time. Because sibling birth orders are not determined by $T$, a time-resolved binary phylogeny is specified by an ordering $\sigma_i = (\sigma_{i,0} = i, \sigma_{i,1}, \dots, \sigma_{i,d_i})$ of the children of every node, with $t_{\sigma_{i,0}} \le t_{\sigma_{i,1}} \le \cdots \le H$.

**Likelihood.** Intervals between consecutive births from clone $i$ are Erlang with shape 2 and rate $\theta_i$, and the last interval before sampling is exponential, so

$$p(T \mid \theta, t, H, \sigma) = \prod_{i=0}^{n}\Big(\prod_{j=1}^{d_i}\theta_i^2\,(t_{\sigma_{i,j}} - t_{\sigma_{i,j-1}})\,e^{-\theta_i (t_{\sigma_{i,j}} - t_{\sigma_{i,j-1}})}\Big)\,\theta_i\,e^{-\theta_i (H - t_{\sigma_{i,d_i}})},$$

$$L(T \mid \theta, t, H, \sigma) = \sum_{i=0}^n \theta_i t_i + \sum_{i=0}^n\sum_{j=1}^{d_i}\log(t_{\sigma_{i,j}} - t_{\sigma_{i,j-1}}) - H\sum_{i=0}^n \theta_i + \sum_{i=0}^n (2d_i + 1)\log\theta_i .$$

**Theorem.** For fixed orderings $\sigma$:

1. If $\theta_i > 0$ for all $i$ and every gap $t_{\sigma_{i,j}} - t_{\sigma_{i,j-1}}$, $1 \le j \le d_i$, is positive, then $p > 0$ and $\log p = L$.
2. For fixed $\theta$, $(t, H) \mapsto L$ is concave on the convex set where all these gaps are positive, so maximizing $L$ over $(t, H)$ under the linear constraints $t_0 = 0$, $0 \le t_i \le H$ is a convex problem.
3. For fixed $t$, $H$ and the other rates, $\partial L/\partial\theta_i = t_i - H + (2d_i + 1)/\theta_i$ at every $\theta_i > 0$.
4. If $t_i < H$ for all $i$, the rates $\theta_i^* = (2d_i + 1)/(H - t_i)$ are positive, and every other positive rate vector gives a strictly smaller $L$.
5. If $t_i < H$ for all $i$, the source's expected-rate update of its EM procedure, $\theta_i = d_i/(H - t_i)$ (Eq. 4), is smaller than $\theta_i^*$ for every $i$; it is not the maximizer.

## Remarks

The source's claims beyond the statement above.

For fixed positive rates $\theta$, the source states a recurrence for the optimal log-likelihood $L_{T,\theta}(H) = \max_{\sigma, t} L(T \mid \theta, t, H, \sigma)$ over the orderings of the root's children (Lemma 1, Eq. 6), written up to $\approx$, and the stability of the optimal orderings: "Theorem 1. For all large enough H, the optimal ordering $\sigma^*$ that maximizes (5) is the same." (Section 2.2.) The declaration `WantedExt.Biology.CancerGenomics.StableMutationOrderingsWanted.stable_optimal_orderings` states the recurrence exactly, in multiplicative form: the optimal likelihood $V_0(H)$ of the tree is the maximum over the orderings $\sigma_0$ of the root's children of $\sup\,\theta_0^{2d+1}e^{-\theta_0 H}\prod_{j=1}^{d}(t_{\sigma_{0,j}} - t_{\sigma_{0,j-1}})\prod_k V_k(H - t_k)$, the supremum over $0 \le t_{\sigma_{0,1}} \le \cdots \le t_{\sigma_{0,d}} \le H$, with $V_k$ the optimal likelihood of the subtree of the root's child $k$. It also states the stability: one ordering $\sigma^*$ of all nodes is optimal for every sampling time $H$ beyond some $H_0$; for some optimal times $t^*$, its restriction to the subtree of each child $k$ of the root is optimal at the horizon $H - t^*_k$; and its root ordering maximizes the recurrence.

## Sources

- V. Tsyvina, A. Zelikovsky, S. Snir, P. Skums, "Inference of mutability landscapes of tumors from single cell sequencing data", PLoS Computational Biology 16(11) (2020) e1008454, Section 2.1 (Eqs 1–3), Section 2.2 (Algorithms 1–2, Eq 4, Lemma 1 with Eq 6, Theorem 1) and Section 2.3, <https://doi.org/10.1371/journal.pcbi.1008454>, PMCID PMC7728263.

# Optimism of the BiLin-UCB maximizer

**Lemma (Du et al., Lemma 5.4).** Let $H,T$ be the positive integer horizon and number of rounds, $s_0$ the initial state, and $\mathcal H$ a hypothesis class containing a realizing hypothesis $f^*$. Write $V_{0,g}(s_0)$ for the predicted start-state value of $g\in\mathcal H$ and $V^*(s_0)$ for the true optimal value, so that realizability gives $V_{0,f^*}(s_0)=V^*(s_0)$. For each round $0\le i<T$ and stage $0\le h<H$, let $\widehat L_{i,h}(g)$ be the average discrepancy score of $g$ on the BiLin-UCB batch and $L_{i,h}(g)$ its mean under that batch's transition law. Suppose $L_{i,h}(f^*)=0$, as given by the bilinear estimation property, and $|\widehat L_{i,h}(g)-L_{i,h}(g)|\le b$ simultaneously for all $i,h,g$, for some $b\ge 0$.

Set the confidence radius to $R=\sqrt T\,b$. At the start of round $0\le t<T$, define the BiLin-UCB version space by

$$
S_t=\left\{g\in\mathcal H:\sum_{i=0}^{t-1}\widehat L_{i,h}(g)^2\le R^2\text{ for every }0\le h<H\right\}.
$$

If $f_t$ is the hypothesis selected by maximizing $V_{0,g}(s_0)$ over $g\in S_t$, then

$$
V_{0,f_t}(s_0)\ge V^*(s_0).
$$

**Proof.** The feasibility lemma puts $f^*$ in $S_t$ on the simultaneous concentration event with the stated radius. Maximization over $S_t$ gives $V_{0,f_t}(s_0)\ge V_{0,f^*}(s_0)$, and the latter equals $V^*(s_0)$ by realizability.

## Proof depends on

- [Feasibility of the optimal hypothesis in BiLin-UCB](bilin-ucb-optimal-hypothesis-feasibility.md)

## Sources

- S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear classes: a structural framework for provable generalization in RL*, ICML 2021, PMLR 139, 2826–2836; arXiv:2103.10897v3, Definition 4.3, Eq. (2) (p. 12), Algorithm 1 (p. 19), and Lemmas 5.3–5.4 (p. 24). <https://arxiv.org/abs/2103.10897v3>

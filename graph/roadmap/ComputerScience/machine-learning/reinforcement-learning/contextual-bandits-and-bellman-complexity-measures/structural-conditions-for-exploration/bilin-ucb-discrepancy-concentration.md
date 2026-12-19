# Simultaneous discrepancy concentration in BiLin-UCB

**Lemma (Du et al., Lemma 5.1).** Let $H,T,m\in\mathbb Z_{\ge 1}$ be the episode horizon, number of rounds, and batch size, and let $\mathcal H$ be the hypothesis class. Write $\mathcal O=\mathbb R\times\mathcal S\times\mathcal A\times\mathcal S$ for the space of observed transitions $o=(r,s,a,s')$, where $\mathcal S$ is the state space, $\mathcal A$ is the action space, and $r$ is the observed reward. For each $f\in\mathcal H$, let $\ell_f:\mathcal O\times\mathcal H\to\mathbb R$ be its discrepancy function. For a transition law $\mu$ and a batch $D=(o_1,\ldots,o_m)$, the population and empirical means at candidate $g\in\mathcal H$ are $L_{\mu,f}(g)=\mathbb E_{o\sim\mu}[\ell_f(o,g)]$ and $L_{D,f}(g)=m^{-1}\sum_{j=1}^m\ell_f(o_j,g)$.

Suppose there are nonnegative functions $\varepsilon_{\mathrm{gen}}(m,\mathcal H)$ of the batch size and class and $\operatorname{conf}(\eta)$ of the failure level, such that for each fixed $f\in\mathcal H$, each transition law $\mu$, and each $0<\eta<1/2$, an i.i.d. batch $D\sim\mu^m$ satisfies

$$
\sup_{g\in\mathcal H}|L_{D,f}(g)-L_{\mu,f}(g)|\le \varepsilon_{\mathrm{gen}}(m,\mathcal H)\operatorname{conf}(\eta)
$$

with probability at least $1-\eta$. In each round $0\le t<T$, BiLin-UCB selects $f_t\in\mathcal H$ before collecting that round's data. At each stage $0\le h<H$, the batch $D_{t,h}$ is an i.i.d. sample of size $m$ from $\mu_{t,h}$ conditional on the history before that round's collection. The law $\mu_{t,h}$ is obtained by following the greedy policy of $f_t$ before stage $h$ and using the estimation policy of $f_t$ for the stage-$h$ action. Then for $0<\delta<1/3$, with probability at least $1-\delta$, every round $0\le t<T$, stage $0\le h<H$, and candidate $g\in\mathcal H$ satisfy

$$
|L_{D_{t,h},f_t}(g)-L_{\mu_{t,h},f_t}(g)|\le \varepsilon_{\mathrm{gen}}(m,\mathcal H)\operatorname{conf}\!\left(\frac{\delta}{TH}\right).
$$

**Proof.** Conditional on the history before collection, $f_t$ and the law for the new batch are fixed. The single-batch bound applies uniformly over $g$ with failure probability $\eta=\delta/(TH)\in(0,1/2)$. The same failure bound holds after averaging over the history. A union bound over the $TH$ round–stage pairs gives the result.

## Sources

- S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear classes: a structural framework for provable generalization in RL*, ICML 2021, PMLR 139, 2826–2836; arXiv:2103.10897v3, Algorithm 1 (p. 19), Assumption 5.1 (p. 20), and Lemma 5.1 (p. 23). <https://arxiv.org/abs/2103.10897v3>

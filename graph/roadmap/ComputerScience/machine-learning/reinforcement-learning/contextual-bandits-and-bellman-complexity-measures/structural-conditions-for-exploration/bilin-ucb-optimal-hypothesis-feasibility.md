# Feasibility of the optimal hypothesis in BiLin-UCB

**Lemma (Du et al., Lemma 5.3).** Let $T,H,m$ be positive integers giving the number of rounds, the horizon, and the batch size. Let $\mathcal H$ be a hypothesis class containing a realizing hypothesis $f^*$, whose predicted action values equal the true optimal action values. Write $\mathcal O=\mathbb R\times\mathcal S\times\mathcal A\times\mathcal S$ for the space of transitions $o=(r,s,a,s')$, with reward $r$, states $s,s'$ in the state space $\mathcal S$, and action $a$ in the action space $\mathcal A$. For each $f\in\mathcal H$, let $\ell_f:\mathcal O\times\mathcal H\to\mathbb R$ be the discrepancy function. Given a law $\mu$ on $\mathcal O$ and a batch $D=(o_1,\ldots,o_m)$, define the population and empirical means at $g\in\mathcal H$ by $L_{\mu,f}(g)=\mathbb E_{o\sim\mu}[\ell_f(o,g)]$ and $L_{D,f}(g)=m^{-1}\sum_{j=1}^m\ell_f(o_j,g)$.

For each round $0\le i<T$ and stage $0\le h<H$, let $D_{i,h}$ be the batch and $\mu_{i,h}$ its transition law, obtained by following the greedy policy of the selected hypothesis $f_i\in\mathcal H$ before stage $h$ and using its estimation policy for the stage-$h$ action. Write $\widehat L_{i,h}(g)=L_{D_{i,h},f_i}(g)$ and $L_{i,h}(g)=L_{\mu_{i,h},f_i}(g)$. Suppose $L_{i,h}(f^*)=0$ for every $i,h$. In a bilinear class this follows from the estimation identity

$$
|L_{i,h}(g)|=|\langle W_h(g)-W_h(f^*),X_h(f_i)\rangle|,
$$

where $W_h,X_h:\mathcal H\to\mathcal V$ are the stage-$h$ embeddings into a Hilbert space $\mathcal V$ with inner product $\langle\cdot,\cdot\rangle$. On the simultaneous concentration event $|\widehat L_{i,h}(g)-L_{i,h}(g)|\le b$ for all $i,h,g$, with $b\ge 0$, the realizing hypothesis satisfies every BiLin-UCB constraint at the start of each round $0\le t<T$ with radius $R=\sqrt T\,b$:

$$
\sum_{i=0}^{t-1}\widehat L_{i,h}(f^*)^2\le R^2\qquad(0\le h<H).
$$

For the probability guarantee, suppose $f_i$ is chosen before round $i$'s data collection and, conditional on the history immediately before that collection (including the choice of $f_i$), each $D_{i,h}$ consists of $m$ i.i.d. draws from $\mu_{i,h}$. Assume there are nonnegative functions $\varepsilon_{\mathrm{gen}}(m,\mathcal H)$ and $\operatorname{conf}(\eta)$ such that, for each fixed $f\in\mathcal H$, each transition law $\mu$ on $\mathcal O$, and each $0<\eta<1/2$, an i.i.d. batch $D\sim\mu^m$ satisfies

$$
\sup_{g\in\mathcal H}|L_{D,f}(g)-L_{\mu,f}(g)|\le \varepsilon_{\mathrm{gen}}(m,\mathcal H)\operatorname{conf}(\eta)
$$

with probability at least $1-\eta$. Then for $0<\delta<1/3$ and $b=\varepsilon_{\mathrm{gen}}(m,\mathcal H)\operatorname{conf}(\delta/(TH))$, the simultaneous concentration event and hence the feasibility conclusion hold with probability at least $1-\delta$.

**Proof.** Substituting $g=f^*$ in the estimation identity makes the difference of embeddings zero. Since the population mean at $f^*$ is zero, the simultaneous bound gives $|\widehat L_{i,h}(f^*)|\le b$ in each earlier batch. The squared sum is therefore at most $tb^2\le Tb^2=R^2$. Under the stated conditional sampling and single-batch uniform convergence assumptions, the simultaneous discrepancy concentration lemma supplies the event with the specified $b$ and probability.

## Proof depends on

- [Simultaneous discrepancy concentration in BiLin-UCB](bilin-ucb-discrepancy-concentration.md)

## Sources

- S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear classes: a structural framework for provable generalization in RL*, ICML 2021, PMLR 139, 2826–2836; arXiv:2103.10897v3, Definition 4.3, Eq. (2) (p. 12), Algorithm 1 (p. 19), Assumption 5.1 (p. 20), Lemma 5.1 (p. 23), and Lemma 5.3 (p. 24). <https://arxiv.org/abs/2103.10897v3>

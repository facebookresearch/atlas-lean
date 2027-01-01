# Bilinear regret bound for a BiLin-UCB iterate

**Lemma (Du et al., Lemma 5.5).** Consider an episodic MDP with positive integer horizon $H$, start state $s_0$, and true optimal start-state value $V^*(s_0)$. Let $\mathcal H$ contain a realizing hypothesis $f^*$, whose predicted action values agree with the true optimal action values. For $g\in\mathcal H$, write $Q_{h,g}$ for its stage-$h$ action-value prediction, $V_{h,g}$ for the maximum of that prediction over actions, and $\pi_g$ for a policy greedy with respect to the predictions. Set the terminal value $V_{H,g}=0$, and let $V^{\pi_g}(s_0)$ be the true expected total reward of $\pi_g$ from $s_0$.

Let $T\ge 1$ be the number of BiLin-UCB rounds. For each round $0\le i<T$ and stage $0\le h<H$, write $\widehat L_{i,h}(g)$ and $L_{i,h}(g)$ for the empirical and population mean discrepancies of $g$ under that round's stage-$h$ data collection. Suppose $L_{i,h}(f^*)=0$ and $|\widehat L_{i,h}(g)-L_{i,h}(g)|\le b$ for all $i,h,g$, where $b\ge 0$. In each round $0\le t<T$, let $f_t$ maximize $V_{0,g}(s_0)$ over candidates $g\in\mathcal H$ satisfying $\sum_{i=0}^{t-1}\widehat L_{i,h}(g)^2\le Tb^2$ at every stage $0\le h<H$.

Let $W_h,X_h:\mathcal H\to\mathcal V$ be stage-$h$ embeddings into a finite-dimensional or separable Hilbert space $\mathcal V$ with inner product $\langle\cdot,\cdot\rangle$. Suppose that for every $0\le t<T$ and $0\le h<H$,

$$
\Bigl|\mathbb E_{a_{0:h}\sim\pi_{f_t}}[Q_{h,f_t}(s_h,a_h)-r_h-V_{h+1,f_t}(s_{h+1})]\Bigr|\le |\langle W_h(f_t)-W_h(f^*),X_h(f_t)\rangle|.
$$

Here the expectation includes states, actions, and rewards under the true MDP when $\pi_{f_t}$ chooses the actions through stage $h$; $s_h,a_h,r_h$ are the stage-$h$ state, action, and observed reward. Then for every $0\le t<T$,

$$
V^*(s_0)-V^{\pi_{f_t}}(s_0)\le \sum_{h=0}^{H-1}|\langle W_h(f_t)-W_h(f^*),X_h(f_t)\rangle|.
$$

**Proof.** The optimism lemma applied with radius $\sqrt T\,b$ gives $V_{0,f_t}(s_0)\ge V^*(s_0)$. On a trajectory of $\pi_{f_t}$, greediness gives $Q_{h,f_t}(s_h,a_h)=V_{h,f_t}(s_h)$. The sum of the displayed residuals thus telescopes to $V_{0,f_t}(s_0)-\sum_{h=0}^{H-1}r_h$ because the terminal value is zero. Taking expectations yields $V_{0,f_t}(s_0)-V^{\pi_{f_t}}(s_0)$, which bounds the true optimality gap by optimism. Applying the residual inequality at each stage gives the claimed sum of bilinear terms.

## Proof depends on

- [Optimism of the BiLin-UCB maximizer](bilin-ucb-optimism.md)

## Sources

- S. S. Du, S. M. Kakade, J. D. Lee, S. Lovett, G. Mahajan, W. Sun and R. Wang, *Bilinear classes: a structural framework for provable generalization in RL*, ICML 2021, PMLR 139, 2826–2836; arXiv:2103.10897v3, Definition 4.3, Eqs. (1)–(2) (p. 12), Algorithm 1 (p. 19), and Lemmas 5.4–5.5 (pp. 24–25). <https://arxiv.org/abs/2103.10897v3>

# Delimiter-state transition bounds survive conditioning on the observed prefix

Let $P_{\theta^*}$ and $P_\theta$ be the laws of two hidden Markov models on the same finite nonempty hidden state set $\mathcal H$ and finite nonempty token alphabet $\mathcal A$. Write $H_t$ and $Z_t$ for the hidden state and observed token at time $t\ge 1$. For each $\eta\in\{\theta^*,\theta\}$, the time-homogeneous hidden transition kernel is $K_\eta(h,a)=P_\eta(H_{t+1}=a\mid H_t=h)$, with each row specified by the model even when $H_t=h$ has probability zero. In both models, a designated token $d\in\mathcal A$ is emitted with probability one by each state in a nonempty set $D\subseteq\mathcal H$ and with probability zero by every other state. Suppose that for every $h\in\mathcal H$ and $a\in D$, $K_{\theta^*}(h,a)>c_1>0$ and $K_\theta(h,a)<c_2$, where $c_1,c_2$ are real constants. Fix an integer $m\ge 1$ and a word $w\in\mathcal A^m$, and let $B=\{(Z_1,\ldots,Z_m)=w\}$. If $B$ has positive probability in both models, then for each $a\in D$,

$$
P_{\theta^*}(H_{m+1}=a\mid B)>c_1,\qquad P_\theta(H_{m+1}=a\mid B)<c_2.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- S. M. Xie, A. Raghunathan, P. Liang, and T. Ma, "An Explanation of In-context Learning as Implicit Bayesian Inference", ICLR (2022), arXiv:2111.02080v6, Appendix B, Proposition 1, equations (25)–(28), p. 16.

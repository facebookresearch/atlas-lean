# Demonstration KL divergence is the sum of expected tokenwise divergences

For a finite nonempty token alphabet $\mathcal A$ and an integer $k\ge 1$, let $Q$ be the prompt law of a single length-$k$ demonstration from the target concept $\theta^*$, and let $P_\theta$ be the length-$k$ observation law under the pretraining hidden Markov model for concept $\theta$. For $1\le j\le k$, let $Q_{<j}(u)$ be the prompt probability of the prefix $u\in\mathcal A^{j-1}$. Write $Q_j(\cdot\mid u)$ and $P_{\theta,j}(\cdot\mid u)$ for the conditional laws of token $j$ given that prefix, using the empty prefix at $j=1$ and any probability vector for a conditional law on a prefix of probability zero under its own law. Use $\mathrm{KL}(U\|V)=\sum_{a:U(a)>0}U(a)\log(U(a)/V(a))$ on finite sets, with natural logarithms and a contribution of $+\infty$ if $U(a)>0$ and $V(a)=0$. The per-position divergence $\mathrm{KL}_j(\theta^*\|\theta)$ is the average of $\mathrm{KL}(Q_j(\cdot\mid u)\|P_{\theta,j}(\cdot\mid u))$ over prefixes with $Q_{<j}(u)>0$, weighted by $Q_{<j}(u)$. Then, allowing $+\infty$ on both sides,

$$
\mathrm{KL}(Q\|P_\theta)=\sum_{j=1}^{k}\mathrm{KL}_j(\theta^*\|\theta).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- S. M. Xie, A. Raghunathan, P. Liang, and T. Ma, "An Explanation of In-context Learning as Implicit Bayesian Inference", ICLR (2022), arXiv:2111.02080v6, Section 3.3.1, equation (12), p. 7; Appendix D, equations (89)–(92), p. 22.

# Stability under pasting gives time consistency

In the [volatility uncertainty setting](volatility-uncertainty-and-stability-under-pasting.md), if $\mathcal P$ is stable under pasting, then $\mathcal P$ is time-consistent on $L^1_{\mathcal P}$.

## Depends on

- [Volatility uncertainty and stability under pasting](volatility-uncertainty-and-stability-under-pasting.md)

## Proof route

Taking $P'' = P'$ gives the inequality $\ge$. For $\le$, stability under pasting makes the conditional expectations $E_{P'}[X \mid \mathcal F^\circ_\tau]$, for $P' \in \mathcal P(\mathcal F^\circ_\tau, P)$, an upward directed family: paste $P_1$ and $P_2$ on the set where the first conditional expectation is larger. So the essential supremum is an increasing limit of $E_{P_n}[X \mid \mathcal F^\circ_\tau]$ with $P_n \in \mathcal P(\mathcal F^\circ_\tau, P)$, and monotone convergence bounds the left side by $\lim_n E_{P_n}[X \mid \mathcal F^\circ_\sigma]$, which is at most the right side.

## Sources

- M. Nutz and H. M. Soner, "Superhedging and dynamic risk measures under volatility uncertainty", *SIAM Journal on Control and Optimization* 50(4):2065–2089, 2012, <https://doi.org/10.1137/100814925>, read from arXiv:1011.2958v2, whose arXiv comment states that it is forthcoming in the journal: Section 3, Lemma 3.4 and Proposition 3.6(i) with their proofs.

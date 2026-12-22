# Equilibrium of a single seed-bank lineage

**Lemma (Blath, González Casanova, Kurt and Wilke-Berenguer, Definition 2.7 and proof of Proposition 2.9).** Let $c,K>0$. Start the seed-bank block-counting process with intensity $c$ and relative seed-bank size $1/K$ from a single block, either active or dormant. For $t\ge 0$, let $X_t$ be the mark of that block at time $t$. The process $(X_t)_{t\ge 0}$ is a continuous-time Markov chain on $\{\text{active},\text{dormant}\}$, with switching rate $c$ from active to dormant and $cK$ from dormant to active. Its stationary distribution assigns probability $K/(1+K)$ to the active mark and $1/(1+K)$ to the dormant mark. From either initial mark, the law of $X_t$ converges to this distribution as $t\to\infty$.

## Depends on

- [Seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md)

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, <https://arxiv.org/abs/1411.4747v3>, Section 2.2, Definition 2.7, equation (2.5), arXiv v3 p. 10, and Section 2.3, proof of Proposition 2.9, arXiv v3 p. 12.

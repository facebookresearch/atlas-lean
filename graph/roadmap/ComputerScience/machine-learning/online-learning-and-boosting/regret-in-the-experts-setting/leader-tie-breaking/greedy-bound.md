# Greedy loss with deterministic leader selection

For $n>0$ experts with binary round losses, choose any current minimum-loss expert before each
round. Up to horizon $T$, the total loss incurred is at most $n$ times the best fixed expert's
loss plus $n-1$. In fact the additive term can be replaced by $n$ minus the number of experts
tied at the minimum after the last round. This includes the rule choosing the least tied index.

## Remarks

The least-index tie rule's bound is [Greedy (follow-the-leader) loss bound with N experts](../greedy-follow-the-leader-loss-bound.md).

## Sources

- Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.2 and its proof, pp. 9–10 of the author-hosted chapter, give the bound and leader-count invariant for the least-index tie rule. Here the inequality for every selection from the tied set, including $T=0$, is proved.

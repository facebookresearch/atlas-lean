# Zero external regret with swap regret $3m$

For every integer $m \ge 0$, there are deterministic plays and binary losses on three actions over $T = 6m$ rounds with external regret $0$ and swap regret $3m$. In each round the learner puts all probability on one action, and each action incurs a loss of $0$ or $1$. For $m = 0$ there are no rounds and both regrets are zero.

[External regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/external-regret.md) compares the learner's total loss with that of the best fixed action. [Swap regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/swap-regret.md) compares it with the least total loss obtained by applying a single map from actions to actions to every play.

## Related results

- [The ratio of swap to external regret is unbounded](../../../../GameTheory/not-yet-classified/part-02/regret-swap-internal/exists-external-regret-pos-lt-swap-regre.md) (with strictly positive external regret)
- [No bound on swap regret in terms of external regret](../../../../GameTheory/not-yet-classified/part-02/regret-swap-internal/not-exists-swap-regret-le-external-regre.md)
- [External regret is at most swap regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/external-regret-le-swap-regret.md)

## Sources

- A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (Cambridge University Press, 2007), Chapter 4: §4.2, pp. 7–8 of the author-hosted chapter, defines external and swap regret, and Exercise 4.2, p. 28 of that chapter, asks for an example in which the ratio of swap to external regret is unbounded; printed edition (not read; unverified). The values for $6m$ rounds are derived here.

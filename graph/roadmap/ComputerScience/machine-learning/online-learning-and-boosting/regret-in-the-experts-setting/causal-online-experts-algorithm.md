# Causal online algorithm in the experts setting

Fix a finite nonempty set $X$ of actions (experts). A *(randomized) online algorithm*, or full-information policy, $H$ assigns to every round $t \in \mathbb N$ and every history $(\ell_0, \ldots, \ell_{t-1})$ of $t$ earlier loss vectors $\ell_s \in [0,1]^X$ a probability distribution $H(\ell_0, \ldots, \ell_{t-1})$ on $X$; at round $0$ the history is empty. The loss vector of round $t$ itself is not an input.

## Related topics

- [Decision of an online algorithm in a round](decision-of-an-online-algorithm-in-a-round.md)
- [Deterministic online algorithm](deterministic-online-algorithm.md)
- [Best fixed-expert loss](best-fixed-expert-loss.md)
- [Leaders before a round](leaders-before-a-round.md)
- [External regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/external-regret.md)
- [External Regret decisions](external-regret-decisions.md)

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4.

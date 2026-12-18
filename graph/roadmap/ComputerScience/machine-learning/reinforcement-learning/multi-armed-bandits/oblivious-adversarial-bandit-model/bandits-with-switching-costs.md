# Bandits with switching costs: T^{2/3} regret

Dekel, Ding, Koren and Peres proved that adversarial multi-armed bandits with a unit cost for switching arms have minimax regret of order T to the two thirds, a separation from the square root of T rate without switching costs.

**Theorem (Dekel–Ding–Koren–Peres, 2014).** Consider the $K$-armed adversarial bandit problem, $K \ge 2$, over $T$ rounds, with losses $\ell_t(i) \in [0, 1]$ chosen by an oblivious adversary, bandit feedback, and an additional cost of $1$ each time the learner's arm differs from its arm in the previous round. Let the regret be $\mathbb{E}\bigl[\sum_t \ell_t(I_t) + \sum_{t \ge 2}\mathbf{1}[I_t \ne I_{t-1}]\bigr] - \min_i\sum_t\ell_t(i)$. Then there is an algorithm whose regret is $O(K^{1/3}T^{2/3}(\log K)^{1/3})$ for every $T \ge 1$ (and every algorithm that never switches has regret at most $T$), and for every $T \ge K$ and every algorithm there is an oblivious loss sequence on which its regret is $\tilde\Omega(K^{1/3}T^{2/3})$. Consequently, in the regime $T \ge K$ the minimax regret is $\tilde\Theta(K^{1/3}T^{2/3})$; for $T < K$ only the trivial bound $\min\{T, O(K^{1/3}T^{2/3}(\log K)^{1/3})\}$ is claimed.

## Expansion

The upper bound runs Exp3 on blocks of length about $(T/K)^{1/3}$, switching arms only between blocks. The lower bound uses a random-walk construction: the losses of all arms follow a Gaussian random walk along a tree whose parent of round $t$ is $t - 2^{\delta(t)}$, with $\delta(t)$ the 2-adic valuation, clipped to $[0, 1]$, and one randomly chosen arm has a small advantage $\epsilon$. Because all arms share the same random walk, a learner gains information about the advantaged arm only from the differences observed when it switches, and the tree structure ensures that each switch reveals information along only $O(\log T)$ parent edges. A KL-divergence calculation shows that with $o(\epsilon^{-2}/\log T)$-type switching budget the learner cannot identify the good arm, and balancing $\epsilon$ against the switching cost gives $\tilde\Omega(K^{1/3}T^{2/3})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bandits with switching costs and their regret definition.
- The multi-scale random-walk loss construction with clipping, and its information accounting along parent edges.
- Blocked Exp3 for the upper bound.

## Depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Proof depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Sources

- O. Dekel, J. Ding, T. Koren and Y. Peres, "Bandits with switching costs: T^{2/3} regret", Proceedings of the 46th Annual ACM Symposium on Theory of Computing (STOC 2014), 459–467, [doi:10.1145/2591796.2591868](https://doi.org/10.1145/2591796.2591868) (main lower bound and the matching upper bound).

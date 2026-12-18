# Regret in combinatorial online optimization

Audibert, Bubeck and Lugosi determined the minimax regret of online linear optimization over subsets of the hypercube under full information and semi-bandit feedback, and gave bounds under bandit feedback, using online mirror descent with suitable regularizers.

**Theorem (Audibert–Bubeck–Lugosi, 2014).** Let $\mathcal{S} \subseteq \{0,1\}^d$ be a set of actions with $\|v\|_1 = m$ for all $v \in \mathcal{S}$, $1 \le m \le d$. In each of $T$ rounds an oblivious adversary chooses a loss vector $\ell_t \in [0, 1]^d$, the learner chooses $V_t \in \mathcal{S}$ (possibly at random) and suffers $\langle \ell_t, V_t \rangle$; the regret is $\mathbb{E}\sum_t\langle \ell_t, V_t \rangle - \min_{v \in \mathcal{S}}\sum_t\langle \ell_t, v \rangle$. The regret is always at most $mT$, and it is $0$ when $\mathcal{S}$ has a single element (for example $m = d$). Then, for every $\mathcal{S}$ of this form and up to absolute constants, with the lower bounds holding in the source's regimes (for the product-of-simplices sets with at least two coordinates per block, and horizons $T$ large enough relative to $d$ and $m$ that the bounds do not exceed the trivial $mT$): (1) under full information (the learner observes $\ell_t$), online mirror descent with the negative-entropy regularizer has regret $O\bigl(m\sqrt{T\log(d/m)}\bigr)$, and there are sets $\mathcal{S}$ for which every algorithm has regret $\Omega\bigl(m\sqrt{T\log(d/m)}\bigr)$; (2) under semi-bandit feedback (the learner observes $\ell_t(i)$ for the coordinates $i$ with $V_t(i) = 1$), online mirror descent with the regularizer $\sum_i -\sqrt{x_i}$ (INF-type) has regret $O(\sqrt{mdT})$, matching an $\Omega(\sqrt{mdT})$ lower bound for some $\mathcal{S}$; (3) under bandit feedback (only $\langle \ell_t, V_t \rangle$ is observed), the minimax regret over all such $\mathcal{S}$ is at least $\Omega(m\sqrt{dT})$ for some $\mathcal{S}$ and at most $O(m^{3/2}\sqrt{dT\log(d/m)})$ for every $\mathcal{S}$.

## Expansion

All upper bounds are instances of online mirror descent on the convex hull of $\mathcal{S}$, followed by randomized decomposition of the iterate into actions of $\mathcal{S}$ with the right expectation; the regret bound $\frac{F(v) - F(x_1)}{\eta} + \eta\sum_t\|\tilde\ell_t\|_*^2$ is evaluated in local norms for the chosen regularizer $F$, with unbiased loss estimates in the semi-bandit and bandit cases. The full-information and semi-bandit lower bounds use sets $\mathcal{S}$ that are products of simplices (choosing one of $d/m$ coordinates in each of $m$ blocks), on which the learner observes each block separately, so the problem decomposes into $m$ independent experts or bandit problems with the standard minimax lower bounds. Under bandit feedback this decomposition is not available, since only the sum of the $m$ block losses is observed; the source proves the $\Omega(m\sqrt{dT})$ bound by a direct information-theoretic argument for this scalar feedback, not by treating the blocks as independent bandit problems.

Key unstated prerequisites needed before this node is ready for formalization:

- Online mirror descent with negative-entropy and INF-type regularizers in local norms.
- Unbiased loss estimation under semi-bandit and bandit feedback.
- Lower bounds via products of simplices and the experts and bandit lower bounds.

## Depends on

- [Regularized Follow-the-Leader / Online Mirror Descent regret](../../../online-learning-and-boosting/regularized-follow-the-leader-online-mirror-descent-regret.md)

## Proof depends on

- [Regularized Follow-the-Leader / Online Mirror Descent regret](../../../online-learning-and-boosting/regularized-follow-the-leader-online-mirror-descent-regret.md)
- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Sources

- J.-Y. Audibert, S. Bubeck and G. Lugosi, "Regret in online combinatorial optimization", Mathematics of Operations Research 39(1) (2014), 31–45, [doi:10.1287/moor.2013.0598](https://doi.org/10.1287/moor.2013.0598) (main upper and lower bounds for full information, semi-bandit and bandit feedback).

# Regular evolutionarily stable strategies are exponentially stable for payoff-monotonic dynamics

Let $A$ be a real $n \times n$ payoff matrix with strategy simplex $\Delta$, let $\dot x_i = x_i g_i(x)$ be a [payoff-monotonic dynamics](payoff-monotonic-dynamics.md) for $A$, and let $p$ be a [regular evolutionarily stable strategy](../stability-of-boundary-evolutionarily-stable-stra/is-regular-ess.md) of $A$ with support $S$. Assume that the dynamics is nondegenerate at $p$ along the face of $p$: either $S$ has one element, or for some $i, j \in S$ there is $z \in \mathbb R^n$ with $\sum_k z_k = 0$, $z_k = 0$ for $k \notin S$ and $D(g_i - g_j)(p) z \ne 0$.

Then there are $r, C, \alpha > 0$ such that every $x_0 \in \Delta$ with $\|x_0 - p\| < r$ is the initial state of a unique solution $x \colon [0, \infty) \to \Delta$, and

$$
\|x(t) - p\| \le C e^{-\alpha t} \|x_0 - p\| \qquad (t \ge 0).
$$

In particular $p$ is asymptotically stable for the dynamics on $\Delta$. For the replicator dynamics the nondegeneracy assumption holds at every regular evolutionarily stable strategy, and the statement is implied by its [linear stability](../stability-of-boundary-evolutionarily-stable-stra/re-lt-zero.md).

## Depends on

- [Payoff-monotonic dynamics of a matrix game](payoff-monotonic-dynamics.md)
- [Is Regular ESS](../stability-of-boundary-evolutionarily-stable-stra/is-regular-ess.md)

## Proof depends on

- [Linearization of a payoff-monotonic dynamics at a regular evolutionarily stable strategy](linearization-of-payoff-monotonic-dynamics-at-a-regular-ess.md)
- [A regular ESS is linearly stable](../stability-of-boundary-evolutionarily-stable-stra/re-lt-zero.md)
- [Lyapunov's indirect method with existence of solutions](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)

## Expansion

A good expansion first finds the locator of the stability theorem in Cressman's paper and compares the nondegeneracy assumption with Cressman's regularity hypothesis, then gives pages for:

- the forward invariance of $\Delta$ under an equation $\dot x_i = x_i g_i(x)$ with $\sum_i x_i g_i(x) = 0$ and continuously differentiable $g$;
- Lyapunov's indirect method for a field on the hyperplane $\sum_i x_i = 1$, in the coordinates that leave out one strategy.

## Sources

- R. Cressman, *Local stability of smooth selection dynamics for normal form games*, Math. Social Sci. 34 (1997), 1–19 (not read; unverified), for the asymptotic stability of regular evolutionarily stable strategies under smooth payoff-monotonic dynamics.
- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40 (2003), 479–519, Sec. 3.2 (not read; unverified), <https://doi.org/10.1090/S0273-0979-03-00988-1>, for the restatement of Cressman's result.
- J. Hofbauer, *Deterministic evolutionary game dynamics*, in *Evolutionary Game Dynamics*, Proc. Sympos. Appl. Math. 69, Amer. Math. Soc., 2011, 61–79, Section 4, (4.2)–(4.3), p. 72 (not read; unverified), <https://doi.org/10.1090/psapm/069/2882634>, for the definition of payoff-monotonic dynamics.

The statement with the nondegeneracy assumption above is derived here.

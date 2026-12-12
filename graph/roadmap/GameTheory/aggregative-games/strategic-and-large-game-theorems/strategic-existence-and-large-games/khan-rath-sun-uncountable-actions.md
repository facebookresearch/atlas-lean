# Khan-Rath-Sun existence and failure of pure equilibria with infinite actions

Khan, Rath and Sun delimit pure-strategy existence on the Lebesgue unit interval: equilibria exist when the action set is countable and compact, but a continuum action set admits continuous large games with no pure equilibrium.

**Setting.** Let $T=[0,1]$ with Lebesgue measure $\lambda$ on the Lebesgue $\sigma$-algebra. For a compact metric space $A$ let $\mathcal{U}_A=C(A\times\mathcal{M}(A))$ with the supremum norm. A large game with action set $A$ is a measurable map $G:T\to\mathcal{U}_A$; a pure equilibrium is a measurable $f:T\to A$ such that $G_t(f(t),\lambda\circ f^{-1})\ge G_t(a,\lambda\circ f^{-1})$ for all $a\in A$ and $\lambda$-almost every $t$.

**Theorem (Khan–Rath–Sun 1997).**

1. If $A$ is a nonempty countable compact metric space, every large game $G:T\to\mathcal{U}_A$ has a pure-strategy Nash equilibrium.
2. For $A=[-1,1]$ there is a large game $G:T\to\mathcal{U}_A$ with no pure-strategy Nash equilibrium.

The negative part shows that the Lebesgue unit interval lacks the Lyapunov property needed for purification with a continuum of actions; the positive result fails to extend beyond countable action sets.

## Expansion

- Countable case: take a mixed equilibrium and purify it by applying Lyapunov's theorem to the countably many action probabilities, approximating by finitely many actions and passing to the limit with compactness of $A$.
- Counterexample: choose payoffs so that player $t$ is indifferent exactly between $t$ and $-t$ and strictly prefers these to all other actions, and so that consistency forces the action distribution to be symmetric about $0$.
- A pure equilibrium would need a measurable set $E=\{t:f(t)>0\}$ with $\lambda(E\cap I)=\lambda(I)/2$ for every interval $I$, which the Lebesgue density theorem rules out.

## Depends on

- [Nonatomic strategic game](nonatomic-strategic-game.md)

## Proof depends on

None.

## Sources

- [Khan, M. A., Rath, K. P., and Sun, Y. (1997). On the existence of pure strategy equilibria in games with a continuum of players. Journal of Economic Theory 76, 13-46](https://doi.org/10.1006/jeth.1997.2292)

# Brady–Rehbeck menu-dependent stochastic feasibility

In the Brady–Rehbeck model a decision maker with a fixed strict preference chooses the best alternative from a randomly drawn feasible set, whose probability depends on the menu; with all feasible sets given positive weight, choice odds against the outside option recover the weights and the ranking.

**Setting.** $X$ is finite and $a^*\notin X$ is an outside option chosen when the feasible set is empty. A feasibility weight is $\pi:2^X\to[0,\infty)$ with $\pi(\emptyset)>0$. For a menu $A\subseteq X$ the feasible set $D\subseteq A$ is drawn with probability

$$
\pi(D\mid A)=\frac{\pi(D)}{\sum_{E\subseteq A}\pi(E)} .
$$

**Theorem (Brady–Rehbeck 2016 model, full-support finite-menu form).** Suppose $\rho(a^*,A)>0$ on every menu and define $h(A)=1/\rho(a^*,A)$ and $m(D)=\sum_{E\subseteq D}(-1)^{|D\setminus E|}h(E)$. A representation with $\pi(D)>0$ for all $D$ exists if and only if each $m(D)>0$ and there is a strict linear order $\succ$ with

$$
\frac{\rho(a,A)}{\rho(a^*,A)}=\sum_{D\subseteq A:\ D\ne\emptyset,\ a=\max_\succ D}m(D)\qquad(a\in A).
$$

The recovered weights are $\pi(D)=\pi(\emptyset)m(D)$, unique up to a common positive scale. On a binary menu, the higher alternative is the one whose odds relative to the default strictly increase from its singleton odds; hence the order is unique.

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

None.

## Expansion

- Divide by the default probability to cancel the menu normalizer. Its reciprocal is the subset sum of the weights normalized by $\pi(\emptyset)$, so Möbius inversion recovers exactly $m(D)$.
- Conversely set $\pi(D)=m(D)$. Inversion gives the stated default probabilities, and the odds identities give the remaining probabilities.
- In a binary menu the pair weight $m(\{a,b\})>0$ contributes only to the better alternative's odds, proving the identification claim.

## Sources

- [Menu-Dependent Stochastic Feasibility](https://doi.org/10.3982/ecta12694) — Brady, R. L. and Rehbeck, J. (2016), Econometrica 84, 1203–1223.

# Radner review strategies in repeated principal–agent games

As players become patient, simple review strategies, which compare cumulative output over a review phase with a target and punish shortfalls, sustain equilibria of the repeated principal–agent game that are approximately efficient.

**Setting.** A stage game: the principal sets a compensation rule, the agent chooses $a\in A$ finite, output is drawn i.i.d. with mean $m(a)$ and finite variance, and payments depend on output. Let $(\hat u,\hat v)$ be the agent's and principal's payoffs in a one-shot equilibrium, and let $(a^*,w^*)$ be an efficient action–compensation pair with payoffs $(u^*,v^*)$, $u^*>\hat u$ and $v^*>\hat v$. The game is repeated with common discount factor $\delta\in(0,1)$ and payoffs normalized by $1-\delta$.

**Theorem (Radner 1985).** For every $\epsilon>0$ there is $\underline{\delta}<1$ such that for every $\delta\in(\underline{\delta},1)$ the repeated game has a subgame-perfect equilibrium in review strategies with normalized payoffs at least $u^*-\epsilon$ for the agent and $v^*-\epsilon$ for the principal.

**Conventions.** A review strategy pays $w^*$ for a review phase of $L$ periods, then checks whether cumulative output is at least $Lm(a^*)-\kappa L$; after a failure both play the one-shot equilibrium for $P$ periods, then a new review starts.

## Expansion

- Choose $\kappa$, then $L$ large so that, by the law of large numbers, an obedient agent fails a review with small probability.
- Choose $P$ so the punishment outweighs any gain from shirking in a phase, using a bound on deviations that change the failure probability.
- Let $\delta\to1$ with $L$ and $P$ fixed so normalized payoffs approach $(u^*,v^*)$ up to $\epsilon$.

## Depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Proof depends on

None.

## Sources

- [Radner (1985), Repeated Principal-Agent Games with Discounting, Econometrica 53, 1173–1198](https://doi.org/10.2307/1911017)

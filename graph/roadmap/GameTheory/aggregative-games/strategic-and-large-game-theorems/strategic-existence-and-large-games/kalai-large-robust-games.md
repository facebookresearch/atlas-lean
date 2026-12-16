# Kalai's ex-post robustness of equilibria in large games

In large semi-anonymous Bayesian games, equilibria are robust: with overwhelming probability no player wants to revise after seeing the realized types and actions, and the probability of such regret decays exponentially in the number of players.

**Setting.** Fix finite sets $\mathcal{T}$ of types and $\mathcal{A}$ of actions and a constant $L>0$. An $m$-player semi-anonymous Bayesian game assigns each player $i$ a type distribution $\pi_i\in\Delta(\mathcal{T})$, with types drawn independently, and a payoff $u_i(t_i,a_i,e_{-i})\in[0,1]$ depending on the player's type and action and on the empirical distribution $e_{-i}\in\Delta(\mathcal{T}\times\mathcal{A})$ of the other $m-1$ players' type–action pairs, with $|u_i(t_i,a_i,e)-u_i(t_i,a_i,e')|\le L\|e-e'\|_1$. A strategy profile $\sigma$, with $\sigma_i:\mathcal{T}\to\Delta(\mathcal{A})$ and independent randomization, induces a random type–action profile $(t,a)$. For $\varepsilon>0$, a realized profile is $\varepsilon$-ex-post stable if no player $i$ gains more than $\varepsilon$ by replacing $a_i$ with another action against the realized $e_{-i}$.

**Theorem (Kalai 2004).** For every $\varepsilon>0$ there are constants $\alpha>0$ and $\beta\in(0,1)$, depending only on $|\mathcal{T}|$, $|\mathcal{A}|$, $L$ and $\varepsilon$, such that for every $m\ge2$, every $m$-player game in this class and every Bayesian Nash equilibrium $\sigma$

$$
\Pr_\sigma\bigl[(t,a)\text{ is not }\varepsilon\text{-ex-post stable}\bigr]\le\alpha\beta^{m}.
$$

Kalai derives from this robustness to information leakage, revisions and changes in the order of play.

## Expansion

- Under independent types and randomization, the empirical distribution $e_{-i}$ concentrates around its expectation: Hoeffding's inequality bounds deviations of size $\varepsilon/(4L)$ by an exponentially small probability in $m$.
- Equilibrium optimality in expectation together with the Lipschitz bound shows that on the concentration event no alternative action gains more than $\varepsilon$ ex post.
- A union bound over the $m$ players and the finitely many actions keeps the failure probability of the form $\alpha\beta^m$ after adjusting the constants.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kalai, E. (2004). Large robust games. Econometrica 72, 1631-1665](https://doi.org/10.1111/j.1468-0262.2004.00549.x)

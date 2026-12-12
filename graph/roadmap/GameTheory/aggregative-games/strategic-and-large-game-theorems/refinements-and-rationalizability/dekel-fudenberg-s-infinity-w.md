# Dekel-Fudenberg characterization of S-infinity-W

Dekel and Fudenberg show that when players are almost certain of the game's payoffs but face small payoff uncertainty, common knowledge of rationality selects exactly the strategies surviving one round of weak dominance followed by iterated strict dominance.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. Let $W$ be the set of profiles left after deleting, simultaneously for all players, every weakly dominated pure strategy (dominance by mixed strategies allowed), and let $S^\infty W$ be the result of then iteratively deleting strictly dominated strategies until none remain. An $\varepsilon$-elaboration of $G$ is a finite Bayesian game in which each player has a type that is certain of $G$ and, with probability at least $1-\varepsilon$, all players have such types, while other types may have different payoffs.

**Theorem (Dekel–Fudenberg 1990).** A strategy of the unperturbed game survives one round of simultaneous weak-dominance deletion followed by iterated strict-dominance deletion if and only if it is a limit of the unperturbed-payoff-type components of strategies surviving iterated weak-dominance deletion in a strongly convergent sequence of personal-payoff elaborations with common priors. In each elaboration players observe their own payoff functions. Strong convergence requires the conditional probability that all other payoffs are exactly those of the base game, given one's own unperturbed payoff type, to tend to one for every player.

## Expansion

- The first weak-dominance round corresponds to best responses to a full-support conjecture. Subsequent strict-dominance rounds give necessary conditions under strong convergence.
- For the converse, construct personal-type elaborations with a common prior that assigns vanishing mass to payoff types indifferent among all actions. Weak-dominance reductions of those elaborations can retain the required unperturbed-type components.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Dekel, E., and Fudenberg, D. (1990). Rational behavior with payoff uncertainty. Journal of Economic Theory 52, 243-267](https://doi.org/10.1016/0022-0531(90)90033-g)

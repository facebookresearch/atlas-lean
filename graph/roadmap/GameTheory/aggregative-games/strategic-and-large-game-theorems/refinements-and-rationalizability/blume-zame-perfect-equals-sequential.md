# Blume-Zame generic coincidence of perfect and sequential equilibria

Blume and Zame proved, using semialgebraic geometry, that for generic payoffs on any finite extensive form with perfect recall, the perfect equilibria and the sequential equilibria coincide.

**Setting.** Let $\Gamma$ be a finite extensive-form game with perfect recall: a finite tree with chance moves of fixed positive probabilities, information sets partitioning the decision nodes of each player, and terminal payoffs. A behavior strategy assigns to each information set a probability distribution over its actions. An assessment $(b,\mu)$ is a behavior profile with a system of beliefs $\mu$ giving a probability distribution on each information set. It is consistent (Kreps–Wilson) if it is the limit of pairs $(b^k,\mu^k)$ with $b^k$ completely mixed and $\mu^k$ derived from $b^k$ by Bayes' rule, and a sequential equilibrium if it is consistent and $b$ is sequentially rational given $\mu$ at every information set. Fix the game form of $\Gamma$, namely its tree, information sets and chance probabilities, with set $Z$ of terminal nodes and players $1,\dots,n$, and let payoffs $u\in\mathbb{R}^{nZ}$ vary. A behavior profile is perfect (in Selten's extensive-form sense) if it is a limit of completely mixed behavior profiles $b^k$ such that at every information set the action probabilities are best replies against $b^k$ up to the agent's tremble.

**Theorem (Blume–Zame 1994).** For every finite extensive game form with perfect recall there is a closed semialgebraic set $B\subset\mathbb{R}^{nZ}$ of dimension less than $nZ$ such that for every $u\notin B$

$$
\operatorname{Perfect}(\Gamma_u)=\operatorname{SE}(\Gamma_u),
$$

where both sides denote sets of equilibrium behavior profiles.

## Expansion

- Express sequential and perfect equilibria as projections of semialgebraic sets defined by polynomial inequalities in strategies, beliefs and payoffs.
- Show that a sequential equilibrium fails to be perfect only if some strategy is a best reply without being strictly better along the relevant tremble sequences, an algebraic coincidence.
- Apply the Tarski–Seidenberg theorem and dimension theory of semialgebraic sets to see that the payoffs exhibiting such coincidences form a closed lower-dimensional set.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Blume, L. E., and Zame, W. R. (1994). The algebraic geometry of perfect and sequential equilibrium. Econometrica 62, 783-794](https://doi.org/10.2307/2951732)

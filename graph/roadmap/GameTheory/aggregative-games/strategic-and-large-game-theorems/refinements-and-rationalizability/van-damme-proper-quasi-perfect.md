# Van Damme: proper equilibria induce quasi-perfect equilibria

Van Damme showed that a proper equilibrium of the normal form of an extensive game with perfect recall induces a quasi-perfect, and hence sequential, equilibrium in every extensive form with that normal form.

**Setting.** Let $\Gamma$ be a finite extensive-form game with perfect recall: a finite tree with chance moves of fixed positive probabilities, information sets partitioning the decision nodes of each player, and terminal payoffs. A behavior strategy assigns to each information set a probability distribution over its actions. An assessment $(b,\mu)$ is a behavior profile with a system of beliefs $\mu$ giving a probability distribution on each information set. It is consistent (Kreps–Wilson) if it is the limit of pairs $(b^k,\mu^k)$ with $b^k$ completely mixed and $\mu^k$ derived from $b^k$ by Bayes' rule, and a sequential equilibrium if it is consistent and $b$ is sequentially rational given $\mu$ at every information set. By Kuhn's theorem every mixed strategy of $\Gamma$ has an outcome-equivalent behavior strategy. A behavior profile $b$ is quasi-perfect if there are completely mixed behavior profiles $b^k\to b$ such that for every player $i$, every information set $h$ of $i$ and every $k$, the continuation of $b_i$ at $h$ maximizes $i$'s conditional expected payoff at $h$ against $b^k_{-i}$, with $i$'s own future moves given by $b_i$.

**Theorem (van Damme 1984).** If $\sigma$ is a proper equilibrium of the normal form of a finite extensive game with perfect recall, there exists a realization-equivalent behavior profile $b$ that is quasi-perfect. Such a $b$ can be paired with beliefs making a sequential equilibrium. The statement applies separately to each perfect-recall extensive form with that normal form.

## Expansion

- Take completely mixed $\varepsilon_k$-proper profiles converging to $\sigma$, form their behavior representations by conditioning on the player's own earlier moves, and take a convergent subsequence of the behavior profiles.
- Use the properness inequalities on normal-form plans to control conditional probabilities of inferior continuations. This argument selects continuation choices also at information sets that $\sigma$ does not reach; realization equivalence alone does not select them.

## Depends on

- [Proper equilibrium](proper-equilibrium.md)

## Proof depends on

None.

## Sources

- [van Damme, E. (1984). A relation between perfect equilibria in extensive form games and proper equilibria in normal form games. International Journal of Game Theory 13, 1-13](https://doi.org/10.1007/bf01769861)

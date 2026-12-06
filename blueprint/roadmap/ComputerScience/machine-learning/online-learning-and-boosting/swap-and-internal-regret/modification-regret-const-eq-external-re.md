# Regret against the constant maps is external regret

Let $K$ be a nonempty finite type of
actions, $T$ a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds
$t < T$ and actions $i \in K$, such that $\sum_{i \in K} p_t(i) = 1$ for every round $t$, as for
probability distributions. Then the regret against the family of constant maps
$(i \mapsto b)_{b \in K}$ (`modificationRegret`) is the external regret (`externalRegret`)

$$\sum_{t < T} \sum_{i \in K} p_t(i)\,\ell_t(i) - \min_{b \in K} \sum_{t < T} \ell_t(b).$$

## Sources

- A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007, Section 4.2, which notes, for probability distributions $p_t$, that the external regret setting is equivalent to the rules $F_i$, $i \in K$, where $F_i$ always outputs the action $i$.

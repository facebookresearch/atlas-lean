# Regret against all maps is swap regret

Let $K$ be a nonempty finite type of actions, $T$
a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and
actions $i \in K$. Then the regret against the family of all maps $\delta : K \to K$, each indexed
by itself (`modificationRegret`), is the swap regret (`swapRegret`)

$$\sum_{t < T} \sum_{i \in K} p_t(i)\,\ell_t(i)
  - \min_{\delta : K \to K} \sum_{t < T} \sum_{i \in K} p_t(i)\,\ell_t(\delta(i)).$$

## Sources

- A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007, Section 4.2, which defines swap regret as the regret against all maps of the actions to themselves, for probability distributions $p_t$ and losses in $[0, 1]$.

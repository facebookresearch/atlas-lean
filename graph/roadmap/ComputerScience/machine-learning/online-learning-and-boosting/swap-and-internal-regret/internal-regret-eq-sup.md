# Internal regret as the best single switch

Let $K$ be a nonempty finite type of actions,
$T$ a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$
and actions $i \in K$. Then the internal regret (`internalRegret`) is

$$\max_{(a, b) \in K \times K} \sum_{t < T} p_t(a) \bigl(\ell_t(a) - \ell_t(b)\bigr).$$

## Sources

- A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning Research* 8 (2007), Section 2, and "Learning, Regret Minimization, and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007, Section 4.2, both for probability distributions $p_t$ and losses in $[0, 1]$.

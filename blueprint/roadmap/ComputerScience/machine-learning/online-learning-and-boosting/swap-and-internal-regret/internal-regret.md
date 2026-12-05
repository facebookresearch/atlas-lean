# Internal regret

Let $K$ be a nonempty finite type of actions, $T$ a number of rounds,
and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and actions $i \in K$.
For actions $a$ and $b$, let $f_{a \to b}$ (`Function.update id a b`) be the modification rule
that sends $a$ to $b$ and fixes every other action. The internal regret is the regret against the
family $(f_{a \to b})_{(a, b) \in K \times K}$ (`modificationRegret`), indexed by all pairs of
actions, those with $a = b$ included:

$$\max_{(a, b) \in K \times K} \sum_{t < T} \sum_{i \in K}
  p_t(i) \bigl(\ell_t(i) - \ell_t(f_{a \to b}(i))\bigr).$$

## Sources

- A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning Research* 8 (2007), Section 2, for probability distributions $p_t$ and losses in $[0, 1]$, as the regret against the rules $F_{i,j}$, $i \ne j$, with $F_{i,j}(i) = j$ and $F_{i,j}(i') = i'$ for $i' \ne i$, together with the identity. Chapter 4 of *Algorithmic Game Theory* (Cambridge University Press, 2007), Section 4.2, takes the rules $F_{i,j}$ without the identity.

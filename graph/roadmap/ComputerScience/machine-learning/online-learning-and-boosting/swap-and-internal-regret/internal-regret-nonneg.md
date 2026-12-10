# Internal regret is nonnegative

Let $K$ be a nonempty finite type of actions, $T$ a number
of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and actions
$i \in K$. Then the internal regret (`internalRegret`) is nonnegative: for an action $a$, the
rule $f_{a \to a}$, which sends $a$ to $a$ and fixes every other action, is the identity, whose
total gain is $0$.

## Sources

- the internal regret is that of A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning Research* 8 (2007), Section 2, whose rules include the identity. The section does not state the bound.

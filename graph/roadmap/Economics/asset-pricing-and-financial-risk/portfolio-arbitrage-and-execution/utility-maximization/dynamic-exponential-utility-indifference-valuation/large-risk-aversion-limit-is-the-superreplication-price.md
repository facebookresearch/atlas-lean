# Large risk aversion limit of the indifference value is the superreplication price

For the [exponential utility indifference value process](exponential-utility-indifference-value-process.md), for every $t \in [0, T]$, $C_t(B; \alpha) \to C^*_t(B)$ almost surely as $\alpha \to \infty$, and almost surely the convergence holds simultaneously for all $t \in [0, T]$ when right-continuous versions are used.

## Depends on

- [Exponential utility indifference value process](exponential-utility-indifference-value-process.md)

## Proof depends on

- [The indifference value lies between arbitrage-free bounds](indifference-value-lies-between-arbitrage-free-bounds.md)

## Proof route

The arbitrage-free bounds give $C_t(B; \alpha) \le C^*_t(B)$, after identifying $C^*_t(B)$ with the essential supremum over $\mathcal P^{e,f}$ by density of the finite-entropy martingale densities. From below, the dual representation gives, for each $Q \in \mathcal P^{e,f}$, a lower bound $E_Q[B \mid \mathcal F_t]$ minus an entropy term divided by $\alpha$, which vanishes as $\alpha \to \infty$; right-continuity extends the convergence to all $t$ at once.

## Sources

- M. Mania and M. Schweizer, "Dynamic exponential utility indifference valuation", *The Annals of Applied Probability* 15(3):2113–2143, 2005, <https://doi.org/10.1214/105051605000000395>, read from the IMS electronic reprint arXiv:math/0508489v1, which differs from the original only in pagination and typographic detail: Section 6.2, (6.9)–(6.10) and Theorem 19(1) with part (a) of its proof.

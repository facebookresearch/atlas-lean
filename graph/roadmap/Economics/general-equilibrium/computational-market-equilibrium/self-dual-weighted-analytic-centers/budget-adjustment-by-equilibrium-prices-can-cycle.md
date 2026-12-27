# Budget adjustment by equilibrium prices can cycle

Take the [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) with two buyers and two goods, utilities $u_{11} = u_{22} = 1$ and $u_{12} = u_{21} = 2$, and budgets $(e_1, e_2)$.

**Theorem.** With budgets $(2, 1)$ the equilibrium prices are $p = (1, 2)$, and with budgets $(1, 2)$ they are $p = (2, 1)$. So replacing the budgets by the equilibrium prices returns to the initial budgets after two steps.

**Proof.** Take budgets $(2, 1)$, prices $p = (1, 2)$, and give good $2$ to buyer $1$ and good $1$ to buyer $2$. Both goods are fully sold. Buyer $1$ can afford bundles with $x_1 + 2x_2 \le 2$, whose utility $x_1 + 2x_2$ is at most $2$, and her bundle $(0, 1)$ has utility $2$. Buyer $2$ can afford bundles with $x_1 + 2x_2 \le 1$, whose utility $2x_1 + x_2$ is at most $2(x_1 + 2x_2) \le 2$, and her bundle $(1, 0)$ has utility $2$. So these prices and this allocation form an equilibrium.

With budgets $(1, 2)$ and prices $p = (2, 1)$, give good $2$ to buyer $1$ and good $1$ to buyer $2$. Buyer $1$'s utility $x_1 + 2x_2$ is at most $2(2x_1 + x_2) \le 2$ on her budget set $2x_1 + x_2 \le 1$, and her bundle $(0, 1)$ attains $2$. Buyer $2$'s utility $2x_1 + x_2$ is at most $2$ on her budget set $2x_1 + x_2 \le 2$, and her bundle $(1, 0)$ attains $2$.

Equilibrium prices are unique by [the Eisenberg–Gale convex program for linear Fisher markets](../../fisher-markets/eisenberggale-convex-program-for-linear-fisher-markets.md), so these are the equilibrium prices. ∎

## Depends on

- [Linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md)
- [Equilibrium of a linear Fisher market](../../fisher-markets/linear-model/market-equilibrium.md)

## Proof depends on

- [Eisenberg–Gale convex program for linear Fisher markets](../../fisher-markets/eisenberggale-convex-program-for-linear-fisher-markets.md)

## Sources

- Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical Programming*, <https://doi.org/10.1007/s10107-006-0065-5>: Section 3.1, the two-consumer example after Corollary 2, with budgets $w_1 = 2$, $w_2 = 1$. Locators are to the author's revised manuscript dated February 20, 2004 (revised July 15, 2005), by its page numbers; the published pagination was not checked. Page 17.

# Global and domestic social costs of carbon in efficient and Nash emissions

There are finitely many countries $i$. Country $i$ chooses emissions $x_i$ in a nonempty open interval $U_i$ and gets the benefit $B_i(x_i)$, where $B_i$ is differentiable on $U_i$ with a strictly decreasing derivative $B_i'$ there (for instance, $B_i$ twice differentiable with $B_i'' < 0$). Global emissions $X = \sum_i x_i$ cause country $i$ the damage $\alpha_i X$. The *domestic social cost of carbon* (DSCC) of country $i$ is $\alpha_i$. The [*global social cost of carbon*](../global-social-cost-of-carbon.md) (GSCC) is $A = \sum_i \alpha_i$. The [aggregate surplus](../surplus.md) is $\sum_i B_i(x_i) - AX$, country $i$'s [net benefit](../net-benefit.md) is $v_i(x) = B_i(x_i) - \alpha_i X$, and the [emissions game](../emissions-game.md) is the game in which each country $i$ chooses its emissions in $U_i$ and receives its net benefit.

**Theorem.**

1. *(Efficiency.)* Emissions $x^\ast$ with $x^\ast_i \in U_i$ for every $i$ maximize the aggregate surplus over all such emissions if and only if $B_i'(x_i^\ast) = A$ for every $i$, that is, if every country internalizes the GSCC.
2. *(Best responses.)* In the emissions game, emissions $s \in U_i$ are a best response of country $i$ to a profile of the others' emissions if and only if $B_i'(s) = \alpha_i$, whatever the other countries' emissions are.
3. *(Nash equilibrium.)* A profile $\hat x$ is a Nash equilibrium of the emissions game if and only if $B_i'(\hat x_i) = \alpha_i$ for every $i$, that is, if every country internalizes its DSCC, and the game has at most one Nash equilibrium.
4. *(Over-emission.)* If there are at least two countries and $\alpha_i > 0$ for every $i$, then for efficient emissions $x^\ast$ as in part 1 and a Nash equilibrium $\hat x$, every country emits more in the equilibrium, $x^\ast_i < \hat x_i$, and so global emissions are larger, $\sum_i x^\ast_i < \sum_i \hat x_i$.

## Remarks

**Emissions demand.** For a price $p$, country $j$'s *emissions demand* $d_j(p)$ is the solution $x \in U_j$ of $B_j'(x) = p$, when there is one; there is at most one, because $B_j'$ is strictly decreasing. So efficient emissions, if they exist, are $x^\ast_i = d_i(A)$, and a Nash equilibrium, if there is one, is $\hat x_i = d_i(\alpha_i)$. Existence is a separate assumption: with $B_j(x) = x - x^2/2$ on $U_j = (0, 1)$ and $\alpha_j = 1$ no $x \in U_j$ has $B_j'(x) = 1$, and country $j$ has no best response.

## Sources

- M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource Economists* 5(3):673–694, 2018, <https://doi.org/10.1086/697241>; version of record (author-hosted copy of the published article): Section 1 and the efficient and Nash conditions, equations (1)–(4) and footnote 7, printed pp. 676–679.

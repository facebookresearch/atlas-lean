# Global and domestic social costs of carbon in efficient and Nash emissions

There are $n \ge 2$ countries. Country $i$ emits $x_i$ and gets benefit $B_i(x_i)$, with $B_i$ twice differentiable, $B_i' > 0$ on the relevant range and $B_i'' < 0$. Global emissions $X = \sum_ix_i$ cause country $i$ the damage $\alpha_iX$, with $\alpha_i > 0$. The *domestic social cost of carbon* (DSCC) of country $i$ is $\alpha_i$. The *global social cost of carbon* (GSCC) is $A = \sum_i\alpha_i$. For a shadow value $s$ on emissions, country $i$'s emissions demand $x_i(s)$ solves $B_i'(x_i(s)) = s$; it is differentiable with $x_i'(s) = 1/B_i''(x_i(s)) < 0$. Country $i$'s net benefit is $v_i(x) = B_i(x_i) - \alpha_iX$. Interior solutions are assumed throughout.

**Theorem.**

1. *(Efficiency.)* Interior emissions maximize aggregate surplus $\sum_iB_i(x_i) - AX$ if and only if $B_i'(x_i^\ast) = A$ for every $i$, that is, if every country internalizes the GSCC: $x_i^\ast = x_i(A)$.
2. *(Nash equilibrium.)* Country $i$'s net benefit, given the others' emissions $X_{-i}$, is maximized exactly at $B_i'(\hat x_i) = \alpha_i$, whatever $X_{-i}$ is. So the unique Nash equilibrium has every country internalizing its DSCC: $\hat x_i = x_i(\alpha_i)$.
3. *(Over-emission.)* $\hat x_i > x_i^\ast$ for every $i$, and hence $\hat X > X^\ast$.

**Proof.** Aggregate surplus is strictly concave in $x = (x_1, \dots, x_n)$, with partial derivatives $B_i'(x_i) - A$. So the interior maximum is characterized by their vanishing, which proves part 1. Country $i$'s own objective $B_i(x_i) - \alpha_i(x_i + X_{-i})$ is strictly concave in $x_i$, with derivative $B_i'(x_i) - \alpha_i$, independent of $X_{-i}$; this proves part 2. Since $A > \alpha_i$ and $x_i$ is strictly decreasing, $x_i(A) < x_i(\alpha_i)$, which is part 3.

These are the source's equations (1)–(4). Part 2's independence from the others' emissions comes from linear damages, as the source notes in its footnote 7.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource Economists* 5(3):673–694, 2018, <https://doi.org/10.1086/697241>; version of record (author-hosted copy of the published article): Section 1 and the efficient and Nash conditions, equations (1)–(4) and footnote 7, printed pp. 676–679.

# The preferred social cost of carbon exceeds the domestic one and equals the global one for identical countries

In the setting of [global and domestic social costs of carbon](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md), with $n \ge 2$ countries and every $\alpha_i > 0$, suppose a minimum shadow value $s$ on emissions is imposed on all countries. Let $d_j(p)$ be country $j$'s emissions demand defined there, and assume that it exists at every price used below. Country $j$ then emits $x_j(s) = d_j(\max(s, \alpha_j))$, since it internalizes at least its DSCC. Country $i$'s *preferred social cost of carbon* (PSCC) $\tilde s_i$ is the uniform minimum it prefers, the maximizer of $B_i(x_i(s)) - \alpha_i\sum_jx_j(s)$. Assume it is attained at an interior point where every country's emissions are differentiable in $s$, with $x_j' \le 0$ and $x_i' < 0$.

**Theorem.**

1. $\tilde s_i$ satisfies

    $$
    B_i'(x_i(\tilde s_i))\,x_i'(\tilde s_i) = \alpha_i\sum_jx_j'(\tilde s_i),
    $$

    that is,

    $$
    B_i'(x_i(\tilde s_i)) = \alpha_i + \frac{\alpha_i}{x_i'(\tilde s_i)}\sum_{j \neq i}x_j'(\tilde s_i).
    $$

2. *(Above the DSCC.)* If some other country's emissions respond, $\sum_{j \neq i}x_j'(\tilde s_i) < 0$, then $\tilde s_i > \alpha_i$.
3. *(Identical countries.)* If all countries are identical, then $\tilde s = A$, the GSCC.
4. *(Linear demand.)* If $x_j'(s) = b_j < 0$ is constant for every $j$ above its DSCC, and all countries respond at $\tilde s_i$, then

    $$
    \tilde s_i = \alpha_i + \frac{\alpha_i}{b_i}\sum_{j \neq i}b_j.
    $$

    So, with two countries, $\tilde s_i \gtrless A$ if and only if $\alpha_i \gtrless \alpha_j$ when $b_i = b_j$, and if and only if $b_j/b_i \gtrless 1$ when $\alpha_i = \alpha_j$. If $\alpha_j/b_j$ is the same for all $j$, then $\tilde s_i = A$ for every $i$.

**Proof.** *Part 1* is the first-order condition, divided by $x_i'(\tilde s_i) < 0$. *Part 2.* The added term $\frac{\alpha_i}{x_i'}\sum_{j \neq i}x_j'$ is positive, so $B_i'(x_i(\tilde s_i)) > \alpha_i = B_i'(x_i(\alpha_i))$. Since $B_i'$ is decreasing, $x_i(\tilde s_i) < x_i(\alpha_i)$, and since $x_i$ is decreasing, $\tilde s_i > \alpha_i$. *Part 3.* With identical countries the condition reads $B'(x(\tilde s)) = n\alpha = A$, so $\tilde s = A$. *Part 4.* On the responsive range $B_i'(x_i(s)) = s$, and part 1 gives the formula. For $n = 2$, $\tilde s_i - A = \alpha_ib_j/b_i - \alpha_j$, which gives the comparisons. If $b_j = b_i\alpha_j/\alpha_i$ for all $j$, the formula gives $\alpha_i + \sum_{j \neq i}\alpha_j = A$.

This is the source's Section 5.1 with Definition 3 and equations (13)–(15), and its footnote 21. The source's footnote 19 concerns the second-order condition; here the maximizer is assumed interior. Its computed PSCCs for fifteen regions and the voting outcomes of Section 5.2 (Figure 3, Table 1) are not restated.

## Depends on

- [Global and domestic social costs of carbon in efficient and Nash emissions](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md)

## Proof depends on

None beyond the page linked under Depends on.

## Sources

- M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource Economists* 5(3):673–694, 2018, <https://doi.org/10.1086/697241>; version of record (author-hosted copy of the published article): Section 5 with Definition 3 (PSCC), equations (13)–(15) and footnotes 19–21, printed pp. 686–689.

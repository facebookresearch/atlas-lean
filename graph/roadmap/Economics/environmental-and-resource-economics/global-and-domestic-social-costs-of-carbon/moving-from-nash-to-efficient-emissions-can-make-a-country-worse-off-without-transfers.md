# Moving from Nash to efficient emissions can make a country worse off without transfers

In the setting of [global and domestic social costs of carbon](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md), with $n \ge 2$ countries, every $\alpha_i > 0$, assume that efficient emissions $x^\ast$ and a Nash equilibrium $\hat x$ exist, and let $v_i^\ast = B_i(x_i^\ast) - \alpha_iX^\ast$ and $\hat v_i = B_i(\hat x_i) - \alpha_i\hat X$ be country $i$'s net benefits at the efficient and the Nash emissions.

**Theorem.**

1. *(Decomposition.)* For every $i$,

    $$
    v_i^\ast - \hat v_i = \alpha_i\big(\hat X_{-i} - X_{-i}^\ast\big) + \Big(\alpha_i(\hat x_i - x_i^\ast) - \int_{x_i^\ast}^{\hat x_i}B_i'(z)\, dz\Big).
    $$

    The first term is positive and the second is negative.

2. *(Identical countries.)* If all countries have the same $B$ and $\alpha$, then

    $$
    v^\ast - \hat v = \alpha n(\hat x - x^\ast) - \int_{x^\ast}^{\hat x}B'(z)\, dz > 0.
    $$

3. *(Transfers.)* In general $\sum_i(v_i^\ast - \hat v_i) > 0$. So there are transfers $\tau_1, \dots, \tau_n$ with $\sum_i\tau_i = 0$ and $v_i^\ast - \hat v_i + \tau_i > 0$ for every $i$.

**Proof.** *Part 1.*

$$
v_i^\ast - \hat v_i = \alpha_i(\hat X - X^\ast) - \big(B_i(\hat x_i) - B_i(x_i^\ast)\big),
$$

and $\hat X - X^\ast = (\hat X_{-i} - X_{-i}^\ast) + (\hat x_i - x_i^\ast)$. The first term is positive since $\hat x_j > x_j^\ast$ for every $j$. On $(x_i^\ast, \hat x_i)$, $B_i'(z) > B_i'(\hat x_i) = \alpha_i$ by strict concavity, so the bracket is negative.

*Part 2.* By symmetry, $\hat X - X^\ast = n(\hat x - x^\ast)$, and $B'(z) < B'(x^\ast) = \alpha n$ on $(x^\ast, \hat x)$. So the integral is less than $\alpha n(\hat x - x^\ast)$.

*Part 3.* $x^\ast$ uniquely maximizes the aggregate surplus $\sum_iv_i$, and $\hat x \neq x^\ast$, so $G = \sum_i(v_i^\ast - \hat v_i) > 0$. Take $\tau_i = G/n - (v_i^\ast - \hat v_i)$.

These are the source's equations (5)–(8) and its observation on transfers. The sign of the total in part 1 can go either way for heterogeneous countries. The source's simulation with fifteen regions (Figure 2) is not restated here.

## Depends on

- [Global and domestic social costs of carbon in efficient and Nash emissions](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md)

## Proof depends on

None beyond the page linked under Depends on.

## Sources

- M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource Economists* 5(3):673–694, 2018, <https://doi.org/10.1086/697241>; version of record (author-hosted copy of the published article): equations (5)–(8) and the transfer argument, printed pp. 679–681.

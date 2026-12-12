# Voluntary-contribution economy with a pure public good

Agents split their incomes between private consumption and gifts to a pure public good whose supply is the sum of all gifts; an equilibrium is a Nash equilibrium in nonnegative contributions, described through each agent's public-good demand out of full income.

**Setting.** There are $n\ge2$ agents with incomes $w_i>0$. Agent $i$ consumes $x_i\ge0$ of a private good and gives $g_i\ge0$, with $x_i+g_i=w_i$; the public good is $G=\sum_jg_j$ and $G_{-i}=G-g_i$. Utility $u_i(x_i,G)$ is continuous, strictly increasing and strictly quasiconcave on $\mathbb R_{\ge0}^2$. For full income $m\ge0$ let $f_i(m)$ be the unique maximizer in $G$ of $u_i(m-G,G)$ over $0\le G\le m$. Both goods are assumed normal in the strict sense that $f_i$ is continuous, strictly increasing and unbounded with $f_i(0)=0$, and $m\mapsto m-f_i(m)$ is strictly increasing.

**Definition (Voluntary-contribution equilibrium).** A contribution profile $(g_1,\dots,g_n)$ is a Nash equilibrium if each $g_i$ maximizes $u_i(w_i-g,g+G_{-i})$ over $0\le g\le w_i$. Equivalently, for every $i$,

$$
G=\max\{f_i(w_i+G_{-i}),\,G_{-i}\}.
$$

The contributors are $C=\{i:g_i>0\}$. For later use set $\varphi_i(G)=f_i^{-1}(G)-G$, the private consumption agent $i$ would choose as an unconstrained contributor when total supply is $G$; under strict normality $\varphi_i$ is continuous and strictly increasing with $\varphi_i(0)=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bergstrom, Blume and Varian (1986), On the private provision of public goods, Journal of Public Economics: [doi:10.1016/0047-2727(86)90024-1](https://doi.org/10.1016/0047-2727(86)90024-1)

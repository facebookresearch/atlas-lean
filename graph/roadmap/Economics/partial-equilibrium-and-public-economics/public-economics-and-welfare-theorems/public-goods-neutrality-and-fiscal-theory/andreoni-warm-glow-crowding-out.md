# Andreoni warm-glow imperfect crowding out

If donors also value their own gifts, a government grant financed by lump-sum taxes on donors displaces private giving less than one-for-one, so total supply of the public good rises. The neutrality of income redistribution among the donors fails too in general, but to first order it holds when all donors have the same ratio $a_i/(1+b_i)$ of the marginal responses below.

**Setting.** Agents $i=1,\dots,n$ have utility $u_i(x_i,G,g_i)$ with $x_i=w_i-\tau_i-g_i$ and $G=T+\sum_jg_j$, where the government grant $T\ge0$ is financed by lump-sum taxes $\tau_i=s_iT$ with shares $s_i\ge0$, $\sum_is_i=1$, levied on donors. At the equilibrium considered every agent gives a positive amount, and best responses are $g_i=h_i(w_i-\tau_i,\,G_{-i})$ with $G_{-i}=T+\sum_{j\ne i}g_j$ and $h_i$ continuously differentiable. Write $a_i=\partial h_i/\partial w$ and $b_i=\partial h_i/\partial G_{-i}$ there and assume

$$
-1<b_i\le0,\qquad a_i\le1+b_i\ \text{for all }i,\qquad a_i<1+b_i\ \text{for some }i\text{ with }s_i>0 .
$$

Pure altruism, where $u_i$ does not depend on $g_i$, gives $a_i=1+b_i$ for every $i$; the strict inequality is the warm-glow condition.

**Theorem (Andreoni 1990).** The equilibrium supply is differentiable in $T$ and

$$
\frac{dG}{dT}=\frac{1-\sum_is_ia_i/(1+b_i)}{1-\sum_ib_i/(1+b_i)}>0 ,
$$

so private giving $G-T$ changes by more than $-1$ per unit of the grant: the grant is never displaced one-for-one. If all $a_i\ge0$, then $dG/dT\le1$, so private giving does not rise: it falls by less than the grant or stays unchanged. Under pure altruism the numerator is zero and $dG/dT=0$.

## Depends on

- [Voluntary-contribution economy with a pure public good](voluntary-public-good-provision-economy.md)

## Proof depends on

- [Voluntary-contribution economy with a pure public good](voluntary-public-good-provision-economy.md)

## Sources

- Andreoni (1990), Impure altruism and donations to public goods: a theory of warm-glow giving, Economic Journal: [doi:10.2307/2234133](https://doi.org/10.2307/2234133)

# Exponential extinction when alpha(0) is negative

This page is about the continuous-maturity model of cytokine-regulated cell differentiation. It asks what happens to the stem, progenitor and mature cell populations when stem cells cannot grow, even with no mature cells present to suppress them.

**Model.** Let $v(t)$ be the number of mature cells. They regulate the system through the cytokine signal $s=1/(1+kv)$, where $k>0$ is a constant. The signal is maximal when $v=0$ and decreases to $0$ as $v\to\infty$. Stem cells $w(t)$ self-renew at a net rate $\alpha(v)$. Progenitors $u(x,t)$ mature continuously along a maturity variable $x\in[0,x^*]$ at speed $g(x,v)$ while proliferating at rate $p(x)$. Cells leaving at $x^*$ become mature cells, which do not divide and die at rate $\mu$:

$$\frac{dw}{dt}=\alpha(v)w,\qquad \partial_tu+\partial_x\bigl[g(x,v)u\bigr]=p(x)u,\qquad u(0,t)=w(t),\qquad \frac{dv}{dt}=g(x^*,v)\,u(x^*,t)-\mu v .$$

The initial data are nonnegative: $w(0)=w_0\ge0$, $u(x,0)=u_0(x)\ge0$ and $v(0)=v_0\ge0$. Assume that $g_x$ and $g_{xx}$ are bounded and that $p\in C^1$. Assume that $\alpha$ is continuous and decreasing, with values in $[\alpha_\infty,\alpha(0)]$, and that $\alpha(v)\to\alpha_\infty<0$ as $v\to\infty$. Assume also that $0<g_-\le g\le g_+$ for constants $g_-$ and $g_+$. Here $\alpha(0)$ is the net stem-cell growth rate when there are no mature cells.

**Theorem.** If $\alpha(0)<0$, all solutions converge to zero exponentially.

## Expansion

The sign of $\alpha(0)$ decides extinction versus persistence. This is the net stem-cell growth rate when there are no mature cells, that is, at the maximal signal $s=1$.

## Sources

- Marie Doumic, Anna Marciniak-Czochra, Benoit Perthame and Jorge P. Zubelli, "A Structured Population Model of Cell Differentiation", arXiv:1012.0682 (2010), Theorem 3.1, <https://doi.org/10.48550/arXiv.1012.0682>.

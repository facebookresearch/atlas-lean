# Unique positive steady state iff alpha(0) > 0

This page is about the continuous-maturity model of cytokine-regulated cell differentiation. It asks when the model has a time-independent state with stem, progenitor and mature cells all present, and how many such states there are.

**Model.** Let $v(t)$ be the number of mature cells. They regulate the system through the cytokine signal $s=1/(1+kv)$, where $k>0$ is a constant. The signal is maximal when $v=0$ and decreases to $0$ as $v\to\infty$. Stem cells $w(t)$ self-renew at a net rate $\alpha(v)$. Progenitors $u(x,t)$ mature continuously along a maturity variable $x\in[0,x^*]$ at speed $g(x,v)$ while proliferating at rate $p(x)$. Cells leaving at $x^*$ become mature cells, which do not divide and die at rate $\mu$:

$$\frac{dw}{dt}=\alpha(v)w,\qquad \partial_tu+\partial_x\bigl[g(x,v)u\bigr]=p(x)u,\qquad u(0,t)=w(t),\qquad \frac{dv}{dt}=g(x^*,v)\,u(x^*,t)-\mu v .$$

Assume that $g_x$ and $g_{xx}$ are bounded and that $p\in C^1$. Assume that $\alpha$ is continuous and decreasing, with values in $[\alpha_\infty,\alpha(0)]$, and that $\alpha(v)\to\alpha_\infty<0$ as $v\to\infty$. Assume also that $0<g_-\le g\le g_+$ for constants $g_-$ and $g_+$.

A steady state is a time-independent solution $(\bar w,\bar u(x),\bar v)$ of the system:

$$\alpha(\bar v)\bar w=0,\qquad \partial_x\bigl[g(x,\bar v)\bar u\bigr]=p(x)\bar u,\qquad \bar u(0)=\bar w,\qquad g(x^*,\bar v)\,\bar u(x^*)=\mu\bar v .$$

It is strictly positive when $\bar w>0$, $\bar v>0$ and $\bar u(x)>0$ for all $x\in[0,x^*]$.

**Lemma.** A strictly positive steady state exists iff $\alpha(0)>0$, and it is unique.

## Sources

- Marie Doumic, Anna Marciniak-Czochra, Benoit Perthame and Jorge P. Zubelli, "A Structured Population Model of Cell Differentiation", arXiv:1012.0682 (2010), Lemma 4.1, <https://doi.org/10.48550/arXiv.1012.0682>.

# Continuous-maturity model of cytokine-regulated cell differentiation

**Model.** Let $v(t)$ be the number of mature cells. They regulate the system through the cytokine signal $s=1/(1+kv)$, which is maximal when $v=0$ and decreases to $0$ as $v\to\infty$. Stem cells $w(t)$ self-renew at a net rate $\alpha(v)$; progenitors $u(x,t)$ mature continuously along a maturity variable $x\in[0,x^*]$ at speed $g(x,v)$ while proliferating at rate $p(x)$; cells leaving at $x^*$ become mature cells, which do not divide and die at rate $\mu$:

$$\frac{dw}{dt}=\alpha(v)w,\qquad \partial_tu+\partial_x\bigl[g(x,v)u\bigr]=p(x)u,\qquad u(0,t)=w(t),\qquad \frac{dv}{dt}=g(x^*,v)\,u(x^*,t)-\mu v .$$

The initial data are nonnegative: $w(0)=w_0\ge0$, $u(x,0)=u_0(x)\ge0$ and $v(0)=v_0\ge0$. Assume $g_x,g_{xx}$ bounded, $p\in C^1$, $\alpha$ continuous and decreasing with values in $[\alpha_\infty,\alpha(0)]$ and $\alpha(v)\to\alpha_\infty<0$ as $v\to\infty$ (the source's (25)), and $0<g_-\le g\le g_+$. The model is the continuum limit of the multi-compartment hematopoiesis model with many intermediate compartments.

**Theorem.**
1. *(Well-posedness)* For $u_0\in C^1([0,x^*])$ there is a unique global solution, and $w,u,v$ are uniformly bounded.
2. *(Extinction)* If $\alpha(0)<0$, all solutions converge to zero exponentially.
3. *(Persistence)* If $\alpha(0)>0$, $w(0)>0$ and $u_0\in C^1([0,x^*])$, solutions with positive data stay bounded away from zero.
4. *(Steady state)* A strictly positive steady state exists iff $\alpha(0)>0$, and it is unique.

**Stability.** If $g=g(x)$ does not depend on $v$, linearization gives the delay-type characteristic equation

$$\lambda^2+\mu\lambda=\mu\bar v\,\alpha'(\bar v)\,e^{-\tau\lambda},\qquad \tau=\int_0^{x^*}\frac{ds}{g(s)},$$

and for $1<\tau\bar v|\alpha'(\bar v)|<\pi/2$ a Hopf bifurcation occurs at a single value $\mu_0>0$ of the mature-cell death rate $\mu$; for each integer $j\ge1$ with $\tau\bar v|\alpha'(\bar v)|>2j\pi+\pi/2$, a further bifurcation occurs for at least one $\mu_j>0$. For the rates inherited from the discrete compartment model, $g(x,v)=2\bigl[1-\frac{a(x)}{1+kv}\bigr]p(x)$ and $\alpha(v)=p_w\bigl(\frac{2a_w}{1+kv}-1\bigr)$ with $p_w=p(0)$ and $a_w=a(0)>\frac12$ (stem-cell self-renewal fraction $a_w/(1+kv)$), the steady state is locally linearly stable when $g$ is independent of $x$ and $p$ is constant; a non-decreasing proliferation rate can destabilize it.

## Expansion

Along characteristics, the progenitor density at maturity $x$ is the stem-cell output a transit time earlier, amplified by $\exp\int p$; so the feedback from mature cells to stem cells acts with a delay equal to the maturation time $\tau$. Instability therefore comes from delayed negative feedback, as in periodic hematological diseases, while the sign of $\alpha(0)$, the net stem-cell growth rate when there are no mature cells (that is, at the maximal signal $s=1$), decides extinction versus persistence.

## Sources

- Marie Doumic, Anna Marciniak-Czochra, Benoit Perthame and Jorge P. Zubelli, "A Structured Population Model of Cell Differentiation", arXiv:1012.0682 (2010), Section 1 (model and continuum limit, Proposition 1.1), Theorem 2.1, Corollaries 2.4 and 2.6, Theorems 3.1–3.2, Lemma 4.1 and Propositions 4.2–4.3, <https://doi.org/10.48550/arXiv.1012.0682>.

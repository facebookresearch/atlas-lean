# Hopf bifurcation in the mature-cell death rate

This page is about the continuous-maturity model of cytokine-regulated cell differentiation, in the case where the maturation speed does not feel the mature cells. It asks how the stability of the positive steady state changes as the mature-cell death rate varies.

**Model.** Let $v(t)$ be the number of mature cells. They regulate the system through the cytokine signal $s=1/(1+kv)$, where $k>0$ is a constant. Stem cells $w(t)$ self-renew at a net rate $\alpha(v)$. Progenitors $u(x,t)$ mature continuously along a maturity variable $x\in[0,x^*]$ at speed $g(x)$ while proliferating at rate $p(x)$. On this page, $g=g(x)$ does not depend on $v$. Cells leaving at $x^*$ become mature cells, which do not divide and die at rate $\mu$:

$$\frac{dw}{dt}=\alpha(v)w,\qquad \partial_tu+\partial_x\bigl[g(x)u\bigr]=p(x)u,\qquad u(0,t)=w(t),\qquad \frac{dv}{dt}=g(x^*)\,u(x^*,t)-\mu v .$$

Assume that $g_x$ and $g_{xx}$ are bounded and that $p\in C^1$. Assume that $\alpha$ is continuous and decreasing, with values in $[\alpha_\infty,\alpha(0)]$, and that $\alpha(v)\to\alpha_\infty<0$ as $v\to\infty$. Assume also that $0<g_-\le g\le g_+$ for constants $g_-$ and $g_+$. Let $\alpha(0)>0$, so that the model has a positive steady state, which is a time-independent solution with all components positive. Its mature-cell number $\bar v>0$ is the root of $\alpha(\bar v)=0$, so $\bar v$ does not depend on $\mu$. Also, $\alpha'(\bar v)$ is the derivative of $\alpha$ at $\bar v$.

**Linearization.** Linearize the system around the steady state, and look for perturbations proportional to $e^{\lambda t}$ with $\lambda$ a complex number. Then $\lambda$ satisfies the delay-type characteristic equation

$$\lambda^2+\mu\lambda=\mu\bar v\,\alpha'(\bar v)\,e^{-\tau\lambda},\qquad \tau=\int_0^{x^*}\frac{ds}{g(s)},$$

where $\tau$ is the maturation time. A Hopf bifurcation occurs at a value of $\mu$ where a pair of roots $\lambda=\pm i\omega$ (with $\omega>0$) crosses the imaginary axis. Write $\mu_0$ for the value of $\mu$ at which the characteristic equation has a purely imaginary root $\lambda=i\omega$ with $\tau\omega\in(0,\pi/2)$. For an integer $j\ge1$, write $\mu_j$ for a value of $\mu$ at which it has a purely imaginary root $\lambda=i\omega$ with $\tau\omega\in(2j\pi,2j\pi+\pi/2)$. All other parameters stay fixed.

**Proposition.** Let $g=g(x)$ not depend on $v$. Then for $1<\tau\bar v|\alpha'(\bar v)|<\pi/2$ a Hopf bifurcation occurs at a single value $\mu_0>0$ of the mature-cell death rate $\mu$; for each integer $j\ge1$ with $\tau\bar v|\alpha'(\bar v)|>2j\pi+\pi/2$, a further bifurcation occurs for at least one $\mu_j>0$.

## Expansion

Along characteristics, the progenitor density at maturity $x$ is the stem-cell output a transit time earlier, amplified by $\exp\int p$. So the feedback from mature cells to stem cells acts with a delay equal to the maturation time $\tau$. Instability therefore comes from delayed negative feedback, as in periodic hematological diseases.

## Sources

- Marie Doumic, Anna Marciniak-Czochra, Benoit Perthame and Jorge P. Zubelli, "A Structured Population Model of Cell Differentiation", arXiv:1012.0682 (2010), Proposition 4.2, <https://doi.org/10.48550/arXiv.1012.0682>.

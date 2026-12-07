# Linear stability for the discrete-model rates

This page is about the continuous-maturity model of cytokine-regulated cell differentiation, with the maturation and self-renewal rates taken from the discrete multi-compartment model. It asks when the positive steady state is locally linearly stable.

**Model.** Let $v(t)$ be the number of mature cells. They regulate the system through the cytokine signal $s=1/(1+kv)$, where $k>0$ is a constant. Stem cells $w(t)$ self-renew at a net rate $\alpha(v)$. Progenitors $u(x,t)$ mature continuously along a maturity variable $x\in[0,x^*]$ at speed $g(x,v)$ while proliferating at rate $p(x)$. Cells leaving at $x^*$ become mature cells, which do not divide and die at rate $\mu$:

$$\frac{dw}{dt}=\alpha(v)w,\qquad \partial_tu+\partial_x\bigl[g(x,v)u\bigr]=p(x)u,\qquad u(0,t)=w(t),\qquad \frac{dv}{dt}=g(x^*,v)\,u(x^*,t)-\mu v .$$

**Rates from the discrete model.** The rates are

$$g(x,v)=2\Bigl[1-\frac{a(x)}{1+kv}\Bigr]p(x),\qquad \alpha(v)=p_w\Bigl(\frac{2a_w}{1+kv}-1\Bigr),$$

with $p_w=p(0)$ and $a_w=a(0)>\frac12$. Here $a(x)/(1+kv)$ is the fraction of the progeny of a cell at maturity $x$ that stays at the same maturity, so the stem-cell self-renewal fraction is $a_w/(1+kv)$. Let $(\bar w,\bar u,\bar v)$ be the positive steady state of the system, which is its time-independent solution with all components positive. The steady state is locally linearly stable when every root $\lambda$ of the characteristic equation of the system linearized at that state has a negative real part. A non-decreasing proliferation rate is a rate $p(x)$ that does not decrease as $x$ increases.

**Proposition.** For the rates inherited from the discrete compartment model, the steady state is locally linearly stable when $g$ is independent of $x$ and $p$ is constant; a non-decreasing proliferation rate can destabilize it.

## Sources

- Marie Doumic, Anna Marciniak-Czochra, Benoit Perthame and Jorge P. Zubelli, "A Structured Population Model of Cell Differentiation", arXiv:1012.0682 (2010), Proposition 4.3, <https://doi.org/10.48550/arXiv.1012.0682>.

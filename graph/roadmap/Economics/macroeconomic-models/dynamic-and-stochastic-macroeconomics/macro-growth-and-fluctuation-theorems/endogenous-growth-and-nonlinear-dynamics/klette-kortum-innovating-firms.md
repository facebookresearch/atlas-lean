# Klette-Kortum firm-size distribution

In the multiproduct quality-ladder model, firms gain product lines by innovating and lose them to creative destruction at rates proportional to their size; the stationary number of products per firm follows a logarithmic distribution and expected firm growth is independent of size.

**Setting.** Consider a quality-ladder economy with a unit continuum of product lines, each held by one firm. A firm with $m\ge1$ lines innovates at Poisson rate $\lambda m$, capturing a new line, and loses each line at rate $\mu$ to creative destruction, so $m\to m+1$ at rate $\lambda m$ and $m\to m-1$ at rate $\mu m$; a firm exits when $m$ reaches $0$. Entrants arrive at total rate $\eta>0$, each with one line. In a stationary equilibrium the innovation rates $\lambda,\eta>0$ are constant and the creative destruction rate equals total innovation per line,

$$
\mu=\lambda+\eta.
$$

**Theorem (Klette and Kortum 2004).** With $x=\lambda/\mu\in(0,1)$, the stationary mass of firms with $m$ lines is $M_m=\frac{\eta}{\lambda}\frac{x^m}{m}$, so the share of firms with $m$ lines is the logarithmic distribution

$$
p_m=\frac{x^{m}}{m\,\log\frac{1}{1-x}},\qquad m\ge1.
$$

The expected growth rate of a firm's number of lines is $\lambda-\mu$ for every $m$, independent of size, while the variance of growth declines with size.

## Depends on

- [Quality-ladder creative-destruction economy](quality-ladder-economy.md)

## Proof depends on

None.

## Expansion

- Write the Kolmogorov forward equations for $M_m$ with inflow $\eta$ into $m=1$ and set time derivatives to zero.
- Verify that $M_m=\frac{\eta}{\lambda}\frac{x^m}{m}$ satisfies the balance $\lambda(m-1)M_{m-1}+\mu(m+1)M_{m+1}=(\lambda+\mu)mM_m$ for $m\ge2$ and the boundary equation at $m=1$.
- Check that total lines $\sum_mmM_m=\frac{\eta}{\lambda}\frac{x}{1-x}=1$ exactly when $\mu=\lambda+\eta$, and normalize by $\sum_mx^m/m=\log\frac{1}{1-x}$.
- Expected drift and variance of $dm/m$ follow from the jump rates.

## Sources

- [Klette and Kortum, Innovating firms and aggregate innovation, Journal of Political Economy 112 (2004)](https://doi.org/10.1086/422563)

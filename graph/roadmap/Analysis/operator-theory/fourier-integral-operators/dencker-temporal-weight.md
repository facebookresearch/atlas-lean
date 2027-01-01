# Dencker’s time weight at parameter one

Let $\delta_0$ be Dencker’s truncated signed distance and $H_1$ the metric scale for the same symbol and parameter. For each $(t,w)\in\mathbb R\times\mathbb R^{2n}$, write $A(t,w)=H_1(t,w)^{1/2}(1+|\delta_0(t,w)|)$. Dencker’s time weight at parameter one is

$$
m_1(t,w)=\min\left\{1,\inf_{\substack{r,s\in\mathbb R\\r\le t\le s}}\left(|\delta_0(s,w)-\delta_0(r,w)|+\max\{A(r,w),A(s,w)\}\right)\right\}.
$$

## Depends on

- [Dencker’s truncated signed distance](dencker-signed-distance.md)
- [Dencker’s adapted metric scale](dencker-metric-scale.md)

## Proof depends on

None.

## Sources

- Nils Dencker, "The resolution of the Nirenberg–Treves conjecture", Annals of Mathematics 163 (2006), 405–444, doi:10.4007/annals.2006.163.405, Section 5, Definition 5.1, equation (5.1) specialized to parameter one, p. 427.

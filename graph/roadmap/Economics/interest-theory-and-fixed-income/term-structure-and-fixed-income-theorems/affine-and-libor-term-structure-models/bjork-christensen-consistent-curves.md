# Bjork-Christensen consistency of forward-curve families

A finite-dimensional parametrized family of forward curves is locally invariant under an arbitrage-free forward-rate model exactly when the Stratonovich-corrected drift and each volatility field are tangent to the family at every point.

**Setting.** Let $\mathcal{H}$ be a Hilbert space of forward curves on which $\partial_x$ is defined, and consider $\mathrm{d}r_t=\mu(r_t)\,\mathrm{d}t+\sum_{i=1}^d\sigma_i(r_t)\,\mathrm{d}W^i_t$ under the pricing measure, with smooth $\sigma_i:\mathcal{H}\to\mathcal{H}$ and HJM drift

$$
\mu(r)=\partial_xr+\sum_{i=1}^d\sigma_i(r)\int_0^{\cdot}\sigma_i(r)(u)\,\mathrm{d}u .
$$

Let $G:\mathcal{Z}\to\mathcal{H}$, $\mathcal{Z}\subseteq\mathbb{R}^k$ open, be an injective immersion with image $\mathcal{G}$.

**Theorem (Björk and Christensen 1999).** The family $\mathcal{G}$ is locally invariant under the model, meaning that $r_0\in\mathcal{G}$ implies $r_t\in\mathcal{G}$ up to a positive stopping time, if and only if for every $z\in\mathcal{Z}$, with $r=G(z)$,

$$
\mu(r)-\tfrac12\sum_{i=1}^d\sigma_i'(r)\sigma_i(r)\in\operatorname{Im}G_z(z),\qquad \sigma_i(r)\in\operatorname{Im}G_z(z),\quad i=1,\dots,d,
$$

where $\sigma_i'$ is the Fréchet derivative. For state-independent volatility the correction term vanishes.

## Expansion

- Rewrite the dynamics in Stratonovich form, whose drift is $\mu-\tfrac12\sum_i\sigma_i'\sigma_i$.
- Necessity: in a smooth local chart apply the Stratonovich chain rule to $r_t=G(Z_t)$ and compare coefficients.
- Sufficiency: pull the tangent fields back to $\mathcal{Z}$ and solve a finite-dimensional Stratonovich equation for $Z$.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

None.

## Sources

- [T. Björk and B. J. Christensen, Interest rate dynamics and consistent forward rate curves, Mathematical Finance 9 (1999), 323-348](https://doi.org/10.1111/1467-9965.00072)

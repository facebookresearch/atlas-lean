# Theis Confined-Aquifer Similarity Solution

Theis (1935) states that the drawdown around a well pumping at constant rate from an infinite confined aquifer is the exponential-integral similarity solution in the variable $r^2S/(4Tt)$.

Let a homogeneous isotropic confined aquifer of infinite horizontal extent have transmissivity $T>0$ and storativity $S>0$. A fully penetrating well of vanishing radius at $r=0$ pumps at constant rate $Q>0$ from time $t=0$. The drawdown $s(r,t)$ satisfies

$$S\,\partial_t s=T\left(\partial_r^2s+\frac{1}{r}\partial_r s\right),\qquad r>0,\ t>0,$$

$$s(r,0)=0,\qquad \lim_{r\to\infty}s(r,t)=0,\qquad \lim_{r\to0}2\pi Tr\,\partial_r s(r,t)=-Q.$$

The theorem has two parts.

1. Theis (1935) states that the function

    $$s(r,t)=\frac{Q}{4\pi T}W(u),\qquad u=\frac{r^2S}{4Tt},\qquad W(u)=\int_u^{\infty}\frac{e^{-y}}{y}\,dy,$$

    is $C^{\infty}$ on $r>0,t>0$ and satisfies the equation together with all three conditions, the initial and far-field conditions holding as limits as $t\to0^+$ for fixed $r>0$ and as $r\to\infty$ for fixed $t>0$.

2. Theis (1935) states that the well function has the convergent expansion

    $$W(u)=-\gamma-\ln u-\sum_{k=1}^{\infty}\frac{(-u)^k}{k\,k!},$$

    where $\gamma$ is the Euler–Mascheroni constant. Cooper and Jacob (1946) state that, hence, $s=\frac{Q}{4\pi T}\left(\ln\frac{4Tt}{r^2S}-\gamma\right)+O(u)$ as $u\to0$, which is the Cooper–Jacob approximation.

## Depends on

- [The logarithmic head profile carries the prescribed discharge](../radial-flow-to-wells-well-sources-and-fractional/radial-darcy-head-solves.md)
- [Darcy law with intrinsic permeability and hydraulic head](../../../../Physics/fluid-mechanics/porous-media/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)

## Proof depends on

- [The logarithmic head profile carries the prescribed discharge](../radial-flow-to-wells-well-sources-and-fractional/radial-darcy-head-solves.md)

## Sources

- C. V. Theis, The relation between the lowering of the piezometric surface and the rate and duration of discharge of a well using ground-water storage, *Transactions, American Geophysical Union* 16 (1935), no. 2, pp. 519-524, [DOI:10.1029/tr016i002p00519](https://doi.org/10.1029/tr016i002p00519), at the derivation of the drawdown formula with the exponential-integral well function $W(u)$ and the series for $W(u)$, for item 1 and the series in item 2 (not read; unverified).
- H. H. Cooper and C. E. Jacob, A generalized graphical method for evaluating formation constants and summarizing well-field history, *Transactions, American Geophysical Union* 27 (1946), no. 4, pp. 526-534, [DOI:10.1029/tr027i004p00526](https://doi.org/10.1029/tr027i004p00526), at the truncation of the series for $W(u)$ to its logarithmic terms for small $u$, for the last sentence of item 2 (not read; unverified).

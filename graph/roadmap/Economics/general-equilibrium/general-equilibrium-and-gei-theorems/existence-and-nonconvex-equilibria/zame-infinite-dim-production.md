# Zame existence in infinite-dimensional production economies

Zame proved existence of competitive equilibrium for production economies whose commodity space is an infinite-dimensional Banach lattice, using uniform properness of preferences and technologies to obtain continuous supporting prices.

**Setting.** The commodity space $L$ is a Banach lattice with norm dual $L^*$. Consumers $i=1,\dots,m$ have consumption set $L_+$, endowment $\omega_i\in L_+$ with $\omega=\sum_i\omega_i>0$, and complete, transitive, convex, monotone preferences that are norm-continuous and weakly upper semicontinuous. Firms $j=1,\dots,n$ have convex technologies $Y_j\subseteq L$ with $0\in Y_j$, and consumers own shares $\theta_{ij}\ge 0$ with $\sum_i\theta_{ij}=1$.

**Theorem (Zame 1987).** Suppose all preferences and all technologies are uniformly proper for a common properness vector $v>0$ and the set of attainable allocations is weakly compact. Then there are an attainable allocation $(x^*,y^*)$ and a price $\pi\in L^*_+\setminus\{0\}$ such that each $y_j^*$ maximizes $\pi$ on $Y_j$ and, for every $i$, $\pi(x_i^*)=w_i$ and $x\succ_i x_i^*$ implies $\pi(x)\ge w_i$, where

$$
w_i=\pi(\omega_i)+\sum_{j=1}^{n}\theta_{ij}\,\pi(y_j^*).
$$

If moreover $w_i>0$ for every $i$, for instance when each $\omega_i$ is a quasi-interior point of $L_+$, then $x\succ_i x_i^*$ implies $\pi(x)>w_i$ and $(x^*,y^*,\pi)$ is a competitive equilibrium.

## Depends on

[Uniformly proper preferences](uniformly-proper-preferences.md)

## Proof depends on

None.

## Expansion

- Construct finite-dimensional approximating economies and justify how their endowments, consumption cones and technologies approximate the original data; do not require the approximations to be sublattices containing the original endowments.
- Use uniform properness with one neighborhood $U$ to bound the equilibrium prices of all subeconomies in a common weak-star compact set of $L^*$.
- Take a limit of prices along a net and of allocations using weak compactness of the attainable set; semicontinuity of preferences and convexity give a quasi-equilibrium.
- Upgrade to an equilibrium when every consumer has positive wealth.

## Sources

- [Zame (1987), Competitive Equilibria in Production Economies with an Infinite-Dimensional Commodity Space, Econometrica 55, 1075-1108](https://doi.org/10.2307/1911262)

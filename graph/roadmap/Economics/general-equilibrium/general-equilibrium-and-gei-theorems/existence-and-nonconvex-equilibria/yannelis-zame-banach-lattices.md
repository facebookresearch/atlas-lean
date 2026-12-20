# Yannelis-Zame equilibria in Banach lattices without ordered preferences

Yannelis and Zame proved that exchange economies with an infinite-dimensional Banach lattice commodity space and non-ordered, uniformly proper preferences have quasi-equilibria, which are equilibria when every consumer has positive wealth.

**Setting.** The commodity space is a Banach lattice $L$ with norm dual $L^*$. Consumers $i=1,\dots,m$ have consumption set $L_+$, endowment $\omega_i\in L_+$ with $\omega=\sum_i\omega_i>0$, and strict-preference correspondences $P_i:L_+\rightrightarrows L_+$. An allocation is $x\in(L_+)^m$ with $\sum_i x_i=\omega$.

**Theorem (Yannelis and Zame 1986).** Suppose the order interval $[0,\omega]$ is weakly compact and for every $i$:

- $x\notin\operatorname{co}P_i(x)$ for all $x\in L_+$;
- $P_i$ has weakly open lower sections in $L_+$ and $P_i(x)$ is norm open in $L_+$ for each $x$;
- $P_i$ is uniformly proper with properness vector $\omega$.

Then there are an allocation $x^*$ and a price $\pi\in L^*_+\setminus\{0\}$ such that for every $i$

$$
\pi(x_i^*)=\pi(\omega_i)\quad\text{and}\quad y\in P_i(x_i^*)\ \Longrightarrow\ \pi(y)\ge\pi(\omega_i).
$$

If moreover $\pi(\omega_i)>0$ for every $i$, then $y\in P_i(x_i^*)$ implies $\pi(y)>\pi(\omega_i)$, so $(x^*,\pi)$ is a Walrasian equilibrium.

## Depends on

[Uniformly proper preferences](uniformly-proper-preferences.md)

## Proof depends on

[Shafer-Sonnenschein equilibrium of abstract economies](shafer-sonnenschein-abstract-economy.md)

## Expansion

- For each finite-dimensional sublattice containing $\omega$, apply abstract-economy existence (agents plus a price player) to get an equilibrium of the truncated economy.
- Use uniform properness with vector $\omega$ to bound the induced prices in a weak-star compact set of $L^*$ independent of the sublattice.
- Take limits using weak compactness of $[0,\omega]$ and weakly open lower sections of $P_i$ to obtain the quasi-equilibrium; positive wealth gives the equilibrium.

## Sources

- [Yannelis, The core of an economy without ordered preference, University of Illinois working paper 91-0108](https://hdl.handle.net/2142/28197)
- Yannelis and Zame (1986), Equilibria in Banach lattices without ordered preferences, Journal of Mathematical Economics 15, 85-110.

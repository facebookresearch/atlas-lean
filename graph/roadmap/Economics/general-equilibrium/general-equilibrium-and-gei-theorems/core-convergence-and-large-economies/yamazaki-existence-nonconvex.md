# Yamazaki existence without convexity

Yamazaki proved that atomless economies have competitive equilibria even when consumption sets and preferences are nonconvex, provided endowments are dispersed so that only a negligible set of agents is ever at the minimum-wealth boundary.

**Setting.** Traders form an atomless probability space $(T,\mathcal{T},\mu)$ with $\ell$ commodities. Trader $t$ has a closed consumption set $X_t\subseteq\mathbb{R}^{\ell}$, bounded below uniformly in $t$, possibly nonconvex, with $X_t+\mathbb{R}^{\ell}_{+}\subseteq X_t$; a complete, transitive, continuous, strongly monotone and possibly nonconvex preference $\succsim_t$ on $X_t$; and endowment $\omega(t)\in X_t$, with $\omega$ integrable and $t\mapsto(X_t,\succsim_t)$ measurable.

**Dispersion.** For every $p\in\mathbb{R}^{\ell}_{+}\setminus\{0\}$,

$$
\mu\big(\{t\in T:p\cdot\omega(t)=\inf_{x\in X_t}p\cdot x\}\big)=0 .
$$

**Theorem (Yamazaki 1978).** Under these assumptions there are $p^*\in\mathbb{R}^{\ell}_{+}\setminus\{0\}$ and an integrable $x$ with $x(t)\in X_t$ such that for almost every $t$, $x(t)$ is $\succsim_t$-maximal in $\{z\in X_t:p^*\cdot z\le p^*\cdot\omega(t)\}$, and

$$
\int_T x\,d\mu=\int_T\omega\,d\mu .
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- By Lyapunov's theorem the integral of the demand correspondence is convex even though individual demands are not.
- Dispersion ensures that almost no trader is at the minimum-wealth point, so individual demand is upper hemicontinuous in prices for almost every trader and aggregate demand is upper hemicontinuous.
- Apply a Kakutani fixed point argument to aggregate excess demand on a truncated price set and use strong monotonicity to control the boundary.

## Sources

- [Yamazaki (1978), An Equilibrium Existence Theorem without Convexity Assumptions, Econometrica 46, 541-555](https://doi.org/10.2307/1914230)

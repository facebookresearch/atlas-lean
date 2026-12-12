# Atomless Continuum Exchange Economy

An atomless continuum exchange economy models a market in which every individual trader is negligible. It replaces the finite set of traders of an [exchange economy](../first-welfare-theorem/exchange-economy.md) by an atomless measure space, so that only coalitions of positive measure can affect aggregate quantities.

## Definition

Fix a number $\ell \ge 1$ of commodities and write $\Omega = \mathbb{R}^\ell_+$ for the consumption set. For $w, z \in \mathbb{R}^\ell$ write $w \ge z$ for the coordinatewise order and $w \gg z$ when $w_h > z_h$ for every coordinate $h$. An *atomless continuum exchange economy* $\mathcal{E}$ consists of:

- a finite measure space $(T, \mathcal{T}, \mu)$ of traders with $\mu(T) > 0$ that is *atomless*: every $S \in \mathcal{T}$ with $\mu(S) > 0$ contains some $S' \in \mathcal{T}$ with $0 < \mu(S') < \mu(S)$ (the standard example is $T = [0,1]$ with Lebesgue measure);
- an integrable *initial endowment* $e \colon T \to \Omega$;
- for each trader $t \in T$ a strict preference relation $\succ_t$ on $\Omega$ such that, for any two measurable maps $x, y \colon T \to \Omega$, the set $\{t \in T : x(t) \succ_t y(t)\}$ belongs to $\mathcal{T}$.

An *allocation* is an integrable map $x \colon T \to \Omega$ with

$$
\int_T x \, d\mu = \int_T e \, d\mu .
$$

Allocations that agree $\mu$-almost everywhere are identified. A *coalition* is a set $S \in \mathcal{T}$ with $\mu(S) > 0$. A coalition $S$ *blocks* an allocation $x$ if there is an integrable map $y \colon S \to \Omega$ with $\int_S y \, d\mu = \int_S e \, d\mu$ and $y(t) \succ_t x(t)$ for $\mu$-almost every $t \in S$. The *core* $\operatorname{Core}(\mathcal{E})$ is the set of allocations that no coalition blocks.

A *competitive equilibrium* is a pair $(p, x)$ of a price vector $p \in \mathbb{R}^\ell \setminus \{0\}$ and an allocation $x$ such that, for $\mu$-almost every $t \in T$, the bundle $x(t)$ lies in the budget set

$$
B_t(p) = \{z \in \Omega : p \cdot z \le p \cdot e(t)\}
$$

and no $z \in B_t(p)$ satisfies $z \succ_t x(t)$. An allocation $x$ is *competitive* if $(p, x)$ is a competitive equilibrium for some price vector $p$.

## Standard hypotheses

The theorems in this folder use some of the following hypotheses.

- (A0) *Ordering*: each $\succ_t$ is the strict part of a complete and transitive relation $\succsim_t$ on $\Omega$.
- (A1) *Aggregate positivity*: $\int_T e \, d\mu \gg 0$.
- (A2) *Continuity*: for every $t \in T$ and $z \in \Omega$ the sets $\{w \in \Omega : w \succ_t z\}$ and $\{w \in \Omega : z \succ_t w\}$ are open in $\Omega$.
- (A3) *Strict monotonicity*: if $w, z \in \Omega$, $w \ge z$ and $w \ne z$, then $w \succ_t z$ for every $t \in T$.
- (A4) *Joint measurability*: the set $\{(t, w, z) \in T \times \Omega \times \Omega : w \succ_t z\}$ belongs to $\mathcal{T} \otimes \mathcal{B}(\Omega) \otimes \mathcal{B}(\Omega)$, where $\mathcal{B}(\Omega)$ is the Borel $\sigma$-algebra.

No convexity of preferences is assumed.

## Depends on

- [Exchange Economy](../first-welfare-theorem/exchange-economy.md)

## Sources

- Robert J. Aumann, "Markets with a Continuum of Traders", *Econometrica* 32(1/2):39–50, 1964, [doi:10.2307/1913732](https://doi.org/10.2307/1913732).
- Robert J. Aumann, "Existence of Competitive Equilibria in Markets with a Continuum of Traders", *Econometrica* 34(1):1–17, 1966, [doi:10.2307/1909854](https://doi.org/10.2307/1909854).

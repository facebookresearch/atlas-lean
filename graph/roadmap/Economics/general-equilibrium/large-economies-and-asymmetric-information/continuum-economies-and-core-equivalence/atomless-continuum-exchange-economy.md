# Atomless continuum exchange economy

Fix a number $\ell \ge 1$ of commodities and write $\Omega = \mathbb{R}^\ell_+$ for the consumption set. For $w, z \in \mathbb{R}^\ell$ write $w \ge z$ for the coordinatewise order and $w \gg z$ when $w_h > z_h$ for every coordinate $h$. An *atomless continuum exchange economy* $\mathcal{E}$ consists of:

- a finite measure space $(T, \mathcal{T}, \mu)$ of traders with $\mu(T) > 0$ that is *atomless*: every $S \in \mathcal{T}$ with $\mu(S) > 0$ contains some $S' \in \mathcal{T}$ with $0 < \mu(S') < \mu(S)$;
- an integrable *initial endowment* $e \colon T \to \Omega$;
- for each trader $t \in T$ a relation $\succ_t$ on $\Omega$, the *strict preference* of $t$, such that for any two integrable maps $x, y \colon T \to \Omega$ the set $\{t \in T : x(t) \succ_t y(t)\}$ belongs to $\mathcal{T}$.

An *allocation* is an integrable map $x \colon T \to \Omega$ with

$$
\int_T x \, d\mu = \int_T e \, d\mu .
$$

Allocations that agree $\mu$-almost everywhere are identified. A *coalition* is a set $S \in \mathcal{T}$ with $\mu(S) > 0$. A coalition $S$ *blocks* an allocation $x$ if there is an integrable map $y \colon S \to \Omega$ with $\int_S y \, d\mu = \int_S e \, d\mu$ and $y(t) \succ_t x(t)$ for $\mu$-almost every $t \in S$. The *core* $\operatorname{Core}(\mathcal{E})$ is the set of allocations that no coalition blocks.

A *competitive equilibrium* is a pair $(p, x)$ of a price vector $p \in \mathbb{R}^\ell_+ \setminus \{0\}$ and an allocation $x$ such that, for $\mu$-almost every $t \in T$, the bundle $x(t)$ lies in the budget set

$$
B_t(p) = \{z \in \Omega : p \cdot z \le p \cdot e(t)\}
$$

and no $z \in B_t(p)$ satisfies $z \succ_t x(t)$. An allocation $x$ is *competitive* if $(p, x)$ is a competitive equilibrium for some price vector $p$.

## Remarks

The model replaces the finite set of traders of a [pure exchange economy](../../first-welfare-theorem/exchange-economy.md) by an atomless measure space, so that only coalitions of positive measure can affect aggregate quantities. Aumann takes $T = [0, 1]$ with Lebesgue measure. The definition imposes no completeness, transitivity or convexity on the relations $\succ_t$; the theorems on this topic state the hypotheses they use.


## Sources

- Robert J. Aumann, "Markets with a Continuum of Traders", *Econometrica* 32(1/2):39–50, 1964, [doi:10.2307/1913732](https://doi.org/10.2307/1913732), Section 2: traders, assignments, allocations, the measurability assumption (2.4), coalitions, the core and competitive equilibrium.
- Robert J. Aumann, "Existence of Competitive Equilibria in Markets with a Continuum of Traders", *Econometrica* 34(1):1–17, 1966, [doi:10.2307/1909854](https://doi.org/10.2307/1909854), Section 2: the same model, with each preference $\succ_t$ derived from a complete, reflexive and transitive preference relation $\succsim_t$ (which Aumann calls a preference order).

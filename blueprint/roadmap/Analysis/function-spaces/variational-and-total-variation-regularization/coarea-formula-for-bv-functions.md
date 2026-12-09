# Fleming–Rishel coarea formula for $\mathrm{BV}(\Omega)$ functions

The total variation of any function $u \in \mathrm{BV}(\Omega)$ equals the integral over all thresholds $t \in \mathbb{R}$ of the distributional perimeter of its superlevel sets $\{x \in \Omega : u(x) > t\}$, explaining why total-variation regularization penalizes jump heights linearly while preserving sharp boundaries.

**Theorem (Fleming–Rishel, 1960).** Let $d \ge 1$, let $\Omega \subseteq \mathbb{R}^d$ be a nonempty open set, and for any measurable set $E \subseteq \Omega$ define its **perimeter in $\Omega$** by $\operatorname{Per}(E; \Omega) := \operatorname{TV}(\mathbf{1}_E; \Omega) \in [0, \infty]$. For every $u \in \mathrm{BV}(\Omega)$, the superlevel set $E_t := \{x \in \Omega : u(x) > t\}$ has finite perimeter in $\Omega$ for Lebesgue-almost every $t \in \mathbb{R}$, the map $t \mapsto \operatorname{Per}(E_t; \Omega)$ is Lebesgue measurable, and

$$
\operatorname{TV}(u; \Omega) = \int_{-\infty}^{\infty} \operatorname{Per}\bigl(\{x \in \Omega : u(x) > t\};\ \Omega\bigr)\, dt.
$$

Conversely, if $u \in L^1(\Omega)$ satisfies $\int_{-\infty}^{\infty} \operatorname{Per}(E_t; \Omega)\, dt < \infty$, then $u \in \mathrm{BV}(\Omega)$ and the equality holds.

## Expansion

Split this theorem into three modular sub-lemmas: (1) layer-cake inequality $\operatorname{TV}(u; \Omega) \le \int_{\mathbb{R}} \operatorname{Per}(E_t; \Omega)\, dt$ directly from Fubini's theorem on $\int_\Omega u \operatorname{div} \varphi\, dx$; (2) strict approximation of any $u \in \mathrm{BV}(\Omega)$ by $u_k \in C^\infty(\Omega) \cap \mathrm{BV}(\Omega)$ with $u_k \to u$ in $L^1(\Omega)$ and $\int_\Omega |\nabla u_k|\, dx \to \operatorname{TV}(u; \Omega)$; and (3) the smooth coarea identity $\int_\Omega |\nabla u_k|\, dx = \int_{\mathbb{R}} \operatorname{Per}(\{u_k > t\}; \Omega)\, dt$ passed to the limit via Fatou's lemma and lower semicontinuity of perimeter.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)

## Proof depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Lower semicontinuity and compact embedding of $\mathrm{BV}(\Omega)$](bv-lower-semicontinuity-and-compactness.md)

## Sources

- L. C. Evans and R. F. Gariepy, [*Measure Theory and Fine Properties of Functions*](https://doi.org/10.1201/b18333), rev. ed., CRC Press, 2015: Section 5.5.
- L. Ambrosio, N. Fusco, and D. Pallara, [*Functions of Bounded Variation and Free Discontinuity Problems*](https://global.oup.com/academic/product/functions-of-bounded-variation-and-free-discontinuity-problems-9780198502456), Oxford University Press, 2000: Section 3.4.

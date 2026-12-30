# Hedonic market

Let $X \subseteq \mathbb{R}^{d_1}$ (consumer types), $Y \subseteq \mathbb{R}^{d_2}$ (producer types) and $Z_0 \subseteq \mathbb{R}^{d_3}$ (technologically feasible qualities of an indivisible good) be compact, and let $\mu$ on $X$ and $\nu$ on $Y$ be nonnegative finite measures, which may have atoms and need not have equal total mass. Consumer utility $u$ and producer cost $v$ are continuous functions on neighborhoods of $X \times Z_0$ and $Y \times Z_0$, differentiable in the type with derivatives continuous in (type, quality). Each consumer buys zero or one unit and each producer sells zero or one unit; utility is quasilinear in money and reservation utilities are $0$.

Adjoin two points $\emptyset_d, \emptyset_s \notin Z_0$, staying out for consumers and for producers, and let $Z = Z_0 \cup \{\emptyset_d, \emptyset_s\}$, with $u(x, \emptyset_d) = 0$, $u(x, \emptyset_s) = -1$, $v(y, \emptyset_s) = 0$ and $v(y, \emptyset_d) = 1$.

On $Z$ use the topology of the disjoint union: $Z_0$ has its topology as a subset of $\mathbb{R}^{d_3}$, and $\emptyset_d$ and $\emptyset_s$ are isolated points. A subset of $Z$ is a Borel set if and only if its part in $Z_0$ is one. This is the convention of the formal definition `HedonicMarket` in `Domains/Economics/Market/HedonicMarket.lean`.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with multidimensional types", *Economic Theory* 42:275–315, 2010, <https://doi.org/10.1007/s00199-008-0427-8>: Section 2.1 and the first paragraphs of Section 2.2, with the extensions (1)–(3).

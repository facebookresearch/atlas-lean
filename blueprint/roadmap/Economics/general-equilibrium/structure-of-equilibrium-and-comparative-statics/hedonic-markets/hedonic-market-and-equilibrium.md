# Hedonic market and equilibrium

Let $X \subseteq \mathbb{R}^{d_1}$ (consumer types), $Y \subseteq \mathbb{R}^{d_2}$ (producer types) and $Z_0 \subseteq \mathbb{R}^{d_3}$ (technologically feasible qualities of an indivisible good) be compact, and let $\mu$ on $X$ and $\nu$ on $Y$ be nonnegative finite measures, which may have atoms and need not have equal total mass. Consumer utility $u$ and producer cost $v$ are continuous functions on neighborhoods of $X \times Z_0$ and $Y \times Z_0$, differentiable in the type with derivatives continuous in (type, quality). Each consumer buys zero or one unit and each producer sells zero or one unit; utility is quasilinear in money and reservation utilities are $0$.

Adjoin two points $\emptyset_d, \emptyset_s \notin Z_0$, staying out for consumers and for producers, and let $Z = Z_0 \cup \{\emptyset_d, \emptyset_s\}$, with $u(x, \emptyset_d) = 0$, $u(x, \emptyset_s) = -1$, $v(y, \emptyset_s) = 0$ and $v(y, \emptyset_d) = 1$.

- A *price system* is a continuous $p : Z \to \mathbb{R}$ with $p(\emptyset_d) = p(\emptyset_s) = 0$. Type $x$ consumers *demand* $D(x) = \operatorname{arg\,max}_{z \in Z}\, \bigl(u(x, z) - p(z)\bigr)$ and type $y$ producers *supply* $S(y) = \operatorname{arg\,min}_{z \in Z}\, \bigl(v(y, z) - p(z)\bigr)$.
- The *highest bid price* is $b(z) = \max_{x \in X} u(x, z)$ and the *lowest ask price* is $a(z) = \min_{y \in Y} v(y, z)$; a quality $z$ is *marketable* if $a(z) \le b(z)$, and $p$ is *admissible* if $a(z) \le p(z) \le b(z)$ for every marketable $z$.
- A *demand distribution* for $p$ is a positive measure $\alpha$ on $X \times Z$ carried by the graph of $D$ whose marginal on $X$ is $\mu$; a *supply distribution* is a positive measure $\beta$ on $Y \times Z$ carried by the graph of $S$ whose marginal on $Y$ is $\nu$.
- An *equilibrium* is a triple $(p, \alpha, \beta)$ of an admissible price system and demand and supply distributions for it whose marginals on $Z$ agree on $Z_0$: $\alpha(X \times A) = \beta(Y \times A)$ for every Borel set $A \subseteq Z_0$.

Agents of one type may be indifferent among several qualities, or between trading and staying out; an equilibrium specifies only the proportions of each type making each choice, through the conditional distributions of $\alpha$ and $\beta$ given the type, and the price system keeps out of the market the agents that matching cannot accommodate.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with multidimensional types", *Economic Theory* 42:275–315, 2010, <https://doi.org/10.1007/s00199-008-0427-8>: Section 2 (standing assumptions, Definitions 1, 3, 6 and 7, the extensions (1)–(3)) and Section 3 (Definitions 8 and 9).

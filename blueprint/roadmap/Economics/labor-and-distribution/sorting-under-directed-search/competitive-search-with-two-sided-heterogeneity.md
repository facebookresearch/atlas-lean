
# Competitive search equilibrium with two-sided heterogeneity

This page defines the static directed (competitive) search market of Eeckhout and Kircher (2010), with heterogeneous buyers and sellers who trade one unit.

**Primitives.**
- *Sellers* have observable types $y \in Y = [\underline y, \bar y] \subset \mathbb R_+$, distributed with a measure $S$ (total mass $S(\bar y)$); each seller has one good.
- *Buyers* form a unit mass with privately known types $x \in X = [\underline x, \bar x] \subset \mathbb R_+$, drawn i.i.d. from a distribution function $B$. Both $S$ and $B$ are $C^2$ with strictly positive densities $s$ and $b$.
- *Match value*: $f \colon \mathbb R_+^2 \to \mathbb R_{++}$, twice continuously differentiable with $f_x > 0$ and $f_y > 0$. A buyer of type $x$ who buys from a seller of type $y$ at price $p$ gets $f(x, y) - p$, the seller gets $p$, and an agent who does not trade gets $0$. Feasible prices form $P = [0, f(\bar x, \bar y)]$.
- *Search technology*: at a seller-quality and price pair facing the buyer–seller ratio (queue length) $\lambda \in [0, \infty]$, a seller trades with probability $m(\lambda)$ and a buyer with probability $q(\lambda) = m(\lambda)/\lambda$, where $m \colon [0, \infty] \to [0, 1]$ is strictly increasing, twice continuously differentiable and strictly concave with strictly decreasing elasticity, and $q$ is strictly decreasing. Examples: $m(\lambda) = 1 - e^{-\lambda}$ (urn–ball), $m(\lambda) = 1 - e^{-\beta\lambda}$ with $0 < \beta \le 1$, and $m(\lambda) = \lambda/(1 + \lambda)$.

**Strategies and payoffs.** Sellers post prices; then buyers, observing all posted pairs $(y, p)$, choose a pair to visit or the outside option. These choices are described by measures: $G(y, p)$ is the mass of sellers posting at or below $(y, p)$, and $H(x, y, p)$ the mass of buyers of type at most $x$ visiting a pair at or below $(y, p)$; their marginals satisfy $G_y = S$, $H_x = B$, and the marginal $H_{yp}$ of buyer visits is absolutely continuous with respect to $G$. On the support of $G$ the queue length is the Radon–Nikodym derivative $\lambda(y, p) = dH_{yp}/dG$, and expected payoffs are $\pi(y, p) = m(\lambda(y, p))\,p$ for the seller and $u(x, y, p) = q(\lambda(y, p))\,[f(x, y) - p]$ for the buyer. Off the support of $G$, with $U(x) = \sup_{(y', p') \in \operatorname{supp} G} u(x, y', p')$, the queue length is

$$\lambda(y, p) = \sup\{\lambda' \in \mathbb R_+ : \exists x \in X,\ q(\lambda')[f(x, y) - p] \ge U(x)\},$$

or $0$ when this set is empty.

**Equilibrium.** A pair $(G, H)$ is an *equilibrium* if $(y, p) \in \operatorname{supp} G$ only when $p$ maximizes $\pi(y, \cdot)$, and $(x, y, p) \in \operatorname{supp} H$ only when $(y, p)$ maximizes $u(x, \cdot, \cdot)$.

**Sorting.** Call a buyer type *active* when it does not take the outside option. An equilibrium is *positive assorted* (respectively *negative assorted*) if there is a strictly increasing (respectively strictly decreasing) function $v$ from the active buyer types into $Y$ with $H_{xy}(x, v(x)) = B(x)$ for every active type $x$: buyer type $x$ visits only seller type $v(x)$.

**Elasticity of substitution of the search technology.** For $\lambda \in (0, \infty)$ let

$$a(\lambda) = \frac{m'(\lambda)\,\bigl(\lambda m'(\lambda) - m(\lambda)\bigr)}{\lambda\, m(\lambda)\, m''(\lambda)},$$

which the source calls the elasticity of substitution of the aggregate matching function $M(\beta, \sigma) = \sigma\, m(\beta/\sigma)$. Write $\bar a = \sup_\lambda a(\lambda)$ and $\underline a = \inf_\lambda a(\lambda)$.

## Depends on

None: the definition is stated directly in terms of real numbers, functions, sets and measures; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- J. Eeckhout and P. Kircher, "Sorting and decentralized price competition", *Econometrica* 78(2):539–574, 2010, <https://doi.org/10.3982/ECTA7953>: Section 2 (players, preferences, search technology, extensive form, the queue-length beliefs (3), Definition 1 and the definition of assortative matching) and equation (13) (the function $a$).

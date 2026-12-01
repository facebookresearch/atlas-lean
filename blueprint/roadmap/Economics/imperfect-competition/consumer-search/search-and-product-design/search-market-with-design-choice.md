# Search market with design choice

A continuum of firms of measure $1$ and of consumers of measure $m$. A consumer who buys product $i$ at price $p_i$
gets $v_i + \varepsilon_i - p_i$, where $v_i$ is firm $i$'s quality, distributed across firms by a continuously
differentiable distribution $H$ with support $[\underline v, \bar v]$, and $\varepsilon_i$ is a match value, independent
across firms and consumers. Consumers search sequentially, paying $c$ for each firm they visit to learn its price,
quality and match value. Each firm produces at zero marginal cost and chooses a price $p$ and, at no cost, a design
$s \in [B, N]$, from most-broad $B$ to most-niche $N$; under design $s$ the match value has distribution $F_s$ with a
log-concave density $f_s$ that is positive on a bounded interval $(\underline\theta_s, \bar\theta_s)$. Designs induce
*demand rotations*: there are rotation points $\theta_s^\dagger$, decreasing in $s$, with $\partial F_s(\theta)/\partial s < 0$
for $\theta > \theta_s^\dagger$ and $\partial F_s(\theta)/\partial s > 0$ for $\theta < \theta_s^\dagger$.

Consumers use a reservation threshold $u$: they buy the current product when its utility is at least $u$ and search
on otherwise. If a firm of quality $v$ uses price $p_v$ and design $s_v$, the threshold is the $u$ that equates the
expected gain from one more search with its cost,

$$\int_{-\infty}^{\infty}\Bigl(\int_{u + p_v - v}^{\infty}(v + \varepsilon - p_v - u)\,f_{s_v}(\varepsilon)\,d\varepsilon\Bigr)\,h(v)\,dv = c,$$

where $h$ is the density of $H$; the left-hand side is strictly decreasing in $u$, so there is at most one solution, and
consumers search at all only if $u \ge 0$. Let $\rho = \int \bigl(1 - F_{s_v}(p_v + u - v)\bigr)\,h(v)\,dv$ be the
probability that a consumer who visits a random firm buys there. A firm of quality $v$ with design $s$ and price $p$
then has demand $\frac{m}{\rho}\bigl(1 - F_s(p + u - v)\bigr)$ and profit

$$\Pi_v(p, s) = \frac{m}{\rho}\,p\,\bigl(1 - F_s(p + u - v)\bigr),$$

taking $u$ and $\rho$ as given. An *equilibrium* is a threshold $u$ and a price and design $(p_v, s_v)$ for each
quality $v$ such that $u$ satisfies the search condition above for these strategies and, for every $v$, $(p_v, s_v)$
maximizes $\Pi_v$ given $u$ and the $\rho$ the strategies induce. These are the Nash equilibria of the static game in
which consumers choose $u$ and firms choose prices and designs simultaneously, which the source shows to correspond to
the weak perfect Bayesian equilibria, with passive beliefs, of the sequential search game.

## Depends on

- [Log-concave density](../../../../Probability/high-dimensional-probability/thin-shell-conjecture/is-log-concave-density.md)

## Proof depends on

None.

## Sources

- H. Bar-Isaac, G. Caruana and V. Cuñat, "Search, design, and market structure", *American Economic Review* 102(2):1140–1160, 2012, <https://doi.org/10.1257/aer.102.2.1140>, Section I (the model, the design rotations and footnote 11 on log-concave densities) and Section II
  (the weak perfect Bayesian equilibrium with passive beliefs and its static Nash form, p. 1144; the threshold rule,
  the search condition (4), the purchase probability $\rho$, demand (5) and profit (6), pp. 1144–1145), pp. 1142–1145.

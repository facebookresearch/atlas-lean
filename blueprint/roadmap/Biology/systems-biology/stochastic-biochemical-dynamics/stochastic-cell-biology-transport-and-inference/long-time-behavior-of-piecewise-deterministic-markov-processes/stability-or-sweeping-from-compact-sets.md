# Stability or sweeping from compact sets

This page asks how a partially integral stochastic semigroup on a metric space behaves for large times, when every density spreads over the whole space and the kernel is bounded below near each point. The question is whether mass settles on one density or leaves every compact set.

**Stochastic semigroups.** Let $(E,\Sigma,m)$ be a $\sigma$-finite measure space and $D$ the set of densities ($f \ge 0$, $\|f\|_{L^1} = 1$). A stochastic semigroup $\{P(t)\}_{t\ge0}$ on $L^1(E,\Sigma,m)$ is a $C_0$-semigroup of linear operators on $L^1(E,\Sigma,m)$ that maps $D$ to $D$. Here $\|\cdot\|$ is the norm of $L^1(E,\Sigma,m)$, and "a.e." means $m$-almost everywhere. A density $f_*$ is **invariant** if $P(t)f_* = f_*$ for each $t > 0$. The semigroup is

- **asymptotically stable** if there is a density $f_*$ with $\lim_{t\to\infty}\|P(t)f - f_*\| = 0$ for all $f \in D$ (then $f_*$ is invariant);
- **sweeping** from a set $B$ if $\lim_{t\to\infty}\int_B P(t)f\,dm = 0$ for all $f \in D$, and **sweeping from compact sets** if it is sweeping from every compact set $B \subset E$;
- **partially integral** if there is a measurable kernel $k(t,x,y) \ge 0$ with $P(t)f(x) \ge \int_E k(t,x,y)f(y)\,m(dy)$ for all densities and $\iint k(t,x,y)\,m(dy)\,m(dx) > 0$ for some $t > 0$.

For $y_0 \in E$ and $\varepsilon > 0$, $B(y_0,\varepsilon)$ is the open ball with center $y_0$ and radius $\varepsilon$.

**Theorem.** Let $E$ be a metric space with Borel $\sigma$-algebra $\Sigma$, and let $\{P(t)\}$ be partially integral with kernel $k$ such that (a) $\int_0^\infty P(t)f\,dt > 0$ a.e. for every $f \in D$, and (b) every $y_0 \in E$ has $\varepsilon > 0$, $t > 0$ and a measurable $\eta \ge 0$ with $\int\eta\,dm > 0$ and $k(t,x,y) \ge \eta(x)$ for all $x \in E$, $y \in B(y_0,\varepsilon)$. Then $\{P(t)\}$ is asymptotically stable if it has an invariant density, and sweeping from compact sets otherwise. In particular it is asymptotically stable whenever $E$ is compact.

## Expansion

Partial integrality supplies a nontrivial absolutely continuous lower part of the transition kernel; combined with irreducibility (a), a Foguel-type alternative for stochastic semigroups shows that the semigroup either converges to a unique invariant density or mass escapes every set on which the kernel has a uniform lower bound, which by (b) and a covering argument includes every compact set.

## Sources

- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise Deterministic Markov Processes in Biological Models", in Springer Proceedings in Mathematics & Statistics (2015), 235–255, <https://doi.org/10.1007/978-3-319-12145-1_15>. Published version of arXiv:1512.02093, cited next; locators there refer to the arXiv version.
- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise deterministic Markov processes in biological models", arXiv (2015). Section 4 "Long time behavior", Theorem 2. <https://doi.org/10.48550/arXiv.1512.02093>

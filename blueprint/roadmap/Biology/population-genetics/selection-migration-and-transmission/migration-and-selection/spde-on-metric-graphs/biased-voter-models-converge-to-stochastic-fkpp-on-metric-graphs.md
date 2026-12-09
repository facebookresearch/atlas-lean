# Biased voter models converge to a stochastic FKPP equation on metric graphs

Let $\Gamma = (V, E)$ be a finite metric graph whose edges $e$ are intervals of positive length (every such graph satisfies the volume-doubling and Poincaré conditions of the source's Assumption 1). Let $\alpha_e, \beta_e, \gamma_e \ge 0$ be constants on the edges with $\min_e \alpha_e > 0$, and let $\hat\beta : V \to [0,\infty)$. For each $n$ and each edge $e$, place a set $e^n$ of demes in the interior of $e$ at spacing $1/L^e_n$ (the source drops $n$ from $L^e_n$, $M^e_n$ when convenient), each holding $M^e_n$ individuals of type $1$ or type $0$; demes are neighbours if they are consecutive on the same edge or are both adjacent to the same vertex. For two different edges $e, \tilde e \in E(v)$ at a vertex $v$ put $L^{e,\tilde e} = (d(x,v) + d(v,y))^{-1}$, where $x \in e^n$ and $y \in \tilde e^n$ are the demes adjacent to $v$, and put $L^{e,e} = L^e$. In the biased voter model, independent Poisson clocks at rates $a^{z,w}$ (voter events) and $b^{z,w}$ (selective events) are attached to ordered pairs of individuals $z, w$ at neighbouring demes; at a voter event the individual at $z$ is replaced by an offspring of the one at $w$, and at a selective event this happens only if $w$ has type $1$ (for example a mutant or cancer cell). Let $u^n_t(x)$ be the type-$1$ frequency in deme $x$, with $u^n_t(v)$ the average over the demes adjacent to $v$, linearly interpolated to a continuous function on $\Gamma$.

**Assumption (symmetric conductances; the source's Assumption 4).** The positive numbers $C^n_{\tilde e, e}$, for $e, \tilde e \in E(v)$ and $v \in V$, are symmetric, $C^n_{e,\tilde e} = C^n_{\tilde e, e}$, and

$$\sup_{v\in V}\ \sup_{e,\tilde e\in E(v)} \Big|C^n_{\tilde e,e} - L^{e,\tilde e}\,\Theta(\alpha_e,\alpha_{\tilde e})\Big|\,L^e \to 0 \qquad (n \to \infty)$$

for some symmetric continuous $\Theta$ on $(0,\infty)^2$ with $a \le \Theta(a,b) \le b$ for $a \le b$ and $\Theta(a,a) = a$ (for example $\Theta(a,b) = \sqrt{ab}$); in particular $C^n_{e,e}/L^e \to \alpha_e$.

**Theorem.** Suppose that, as $n \to \infty$:

(a) $1/L^e \to 0$ uniformly in $e \in E$, and every deme $x \in e^n$ adjacent to a vertex $v$ satisfies (the source's Eq. (13))

$$\frac{1}{L^e_n} \le d(x,v) < \frac{2}{L^e_n};$$

(b) $4L^e/M^e \to \gamma_e/\alpha_e$ for every $e \in E$;

(c) $a^{z,w} = 2C^n_{\tilde e, e} L^e/M^e$ for all neighbouring $z \in \tilde e^n$, $w \in e^n$, with $C^n_{\tilde e,e}$ satisfying the symmetric-conductance assumption above;

(d) $b^{z,w} = B^n_e$ whenever $w \in e^n$ is not adjacent to a vertex and $z \sim w$, where $B^n_e \ge 0$ and $2B^n_e M^e \to \beta_e$;

(e) for each $v \in V$, with $x^e_1 \in e^n$ the deme adjacent to $v$ and $x^e_2 \in e^n$ the deme adjacent to $x^e_1$, the vertex selection rates $\widehat B^n_{e,e} := b^{x^e_2, x^e_1}$ and $\widehat B^n_{e,\tilde e} := b^{x^e_1, x^{\tilde e}_1}$ ($\tilde e \ne e$ in $E(v)$) are non-negative and satisfy (the source's Eq. (17))

$$4\sum_{e\in E(v)}\ \sum_{\tilde e\in E(v)} \frac{\widehat B^n_{e,\tilde e}\,M^{\tilde e}}{L^e} \to \hat\beta(v).$$

If $u^n_0 \to f_0$ in $\mathcal{C}_{[0,1]}(\Gamma)$, then $u^n$ converges in distribution in $D([0,\infty), \mathcal{C}_{[0,1]}(\Gamma))$ to the continuous weak solution of

$$
\partial_t u = \alpha_e\,\Delta u + \beta_e\,u(1-u) + \sqrt{\gamma_e\,u(1-u)}\;\dot W \quad \text{on the interior of each edge } e,
$$

with the vertex boundary condition

$$
\sum_{e \in E(v)} \alpha_e\,\partial_{e} u(v) = -\hat\beta(v)\,u(v)\,(1-u(v)) \qquad \text{for each } v \in V,
$$

where $\partial_e u(v)$ is the derivative of $u$ along $e$ at $v$ in the direction pointing away from $v$ into $e$, $\dot W$ is space-time white noise, and $u(0) = f_0$.

## Depends on

- [Coalescing random walks dual to the voter model on a finite graph](../../../../coalescent-theory/structured-and-spatial-coalescents/structured-coalescent/coalescing-random-walks-dual-to-the-voter-moran.md)

## Expansion

The voter mechanism yields the Laplacian (random-walk migration), the selective bias the logistic drift, and the resampling within finite demes the Wright–Fisher noise $\sqrt{\gamma u(1-u)}$, with $\gamma_e$ determined by the ratio of sites per unit length to deme size. At a vertex, selection concentrated on a vanishing neighbourhood leaves a flux condition: Kirchhoff's law perturbed by a selective source $\hat\beta(v)u(1-u)$. The proof uses tightness from uniform heat kernel estimates and a local central limit theorem for the random walks on the discretized graphs, and identifies the limit through a martingale problem with duality. Without vertex selection the condition reduces to Kirchhoff's law, and without selection the limit is a Wright–Fisher SPDE on the graph.

## Sources

- Wai-Tong Louis Fan, "Stochastic PDEs on graphs as scaling limits of discrete interacting systems", *Bernoulli* 27(3) (2021), 1899–1941. <https://doi.org/10.3150/20-BEJ1296>
- Preprint version (the locators in this item follow its numbering): Wai-Tong Louis Fan, *Stochastic PDEs on graphs as scaling limits of discrete interacting systems*, arXiv:1708.01793v4, Assumptions 1 and 4, Example 1 (Eqs. (11)–(12)), Section 3 (Eq. (13)), Theorem 1 with conditions (a)–(e) and Eq. (17) (Section 4), and Theorems 3 and 4 (Section 5). <https://doi.org/10.48550/arXiv.1708.01793>

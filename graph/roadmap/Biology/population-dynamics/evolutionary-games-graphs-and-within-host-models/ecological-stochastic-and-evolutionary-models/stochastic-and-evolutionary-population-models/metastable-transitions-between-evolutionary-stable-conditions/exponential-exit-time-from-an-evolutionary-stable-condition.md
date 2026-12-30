# Exponential exit time from an evolutionary stable condition

This page concerns a stochastic individual-based model of adaptive dynamics on a finite trait graph with rare mutations and a large population. It asks how long the population stays near an evolutionary stable condition before a fit mutant crosses the surrounding fitness valley, and which mutant does so.

**Model.** Traits are the vertices of a finite (possibly directed) graph $G = (V,E)$. In a population with carrying-capacity parameter $K$, an individual of trait $v$ gives birth at rate $b(v)$, its offspring mutating with probability $\mu_K = K^{-1/\alpha}$ ($\alpha > 0$, $\alpha \notin \mathbb{N}$) to a neighbor $w$ with probability $m(v,w)$ (positive exactly on edges), and dies at rate $d(v) + \sum_w c(v,w)N_w/K$, with $c(v,v) > 0$. For a set $\mathbf{v}$ of coexisting traits with Lotka–Volterra equilibrium $\bar n(\mathbf{v})$, the invasion fitness of $w$ is $f(w,\mathbf{v}) = b(w) - d(w) - \sum_{u\in\mathbf{v}}c(w,u)\bar n_u(\mathbf{v})$, assumed nonzero. Measure population sizes on the $K$-exponent scale by $\beta^K_w(t) := \ln\big(1 + N^K_w(t)\big)/\ln K$, so that $N^K_w(t) = K^{\beta^K_w(t)} - 1$.

**Definitions.** The *mutation spreading neighborhood* is $V_\alpha(\mathbf{v}) = \{w : d(\mathbf{v},w) < \alpha\}$. The *stability degree* $L(\mathbf{v})$ is the graph distance from $\mathbf{v}$ to the nearest trait of positive invasion fitness (the width of the fitness valley). $\mathbf{v}$ with exponents $\beta_w = (1 - d(\mathbf{v},w)/\alpha)_+$ is an *evolutionary stable condition* (ESC) if $f(w,\mathbf{v}) < 0$ for all $w \in V_\alpha(\mathbf{v}) \setminus \mathbf{v}$, equivalently $L(\mathbf{v}) > \alpha$. Let $V_{\mathrm{mut}}(\mathbf{v})$ be the fit traits at distance $L(\mathbf{v})$. For a shortest path $\gamma : \mathbf{v} \to w \in V_{\mathrm{mut}}(\mathbf{v})$, with $\rho(u,\mathbf{v}) = b(u)/(b(u) + d(u) + \sum_{v\in\mathbf{v}}c(u,v)\bar n_v(\mathbf{v}))$ and $\lambda(\rho) = \sum_{\ell\ge1}\frac{(2\ell)!}{(\ell-1)!(\ell+1)!}\rho^\ell(1-\rho)^{\ell+1}$,

$$R(\mathbf{v},\gamma) = \bar n_{\gamma_0}(\mathbf{v})\prod_{i=1}^{\lfloor\alpha\rfloor}\frac{b(\gamma_{i-1})m(\gamma_{i-1},\gamma_i)}{|f(\gamma_i,\mathbf{v})|}\; b(\gamma_{\lfloor\alpha\rfloor})m(\gamma_{\lfloor\alpha\rfloor},\gamma_{\lfloor\alpha\rfloor+1})\prod_{j=\lfloor\alpha\rfloor+1}^{L(\mathbf{v})-1}\lambda(\rho(\gamma_j,\mathbf{v}))\,m(\gamma_j,\gamma_{j+1})\;\frac{f(\gamma_{L(\mathbf{v})},\mathbf{v})}{b(\gamma_{L(\mathbf{v})})},$$

$R(\mathbf{v},w) = \sum_\gamma R(\mathbf{v},\gamma)$ over shortest paths ending at $w$, and $R(\mathbf{v}) = \sum_{w\in V_{\mathrm{mut}}(\mathbf{v})}R(\mathbf{v},w)$.

A set $\mathbf v$ and exponents $(\beta^K)_K$ form an *asymptotic ESC* if the traits of $\mathbf v$ coexist at equilibrium $\bar n(\mathbf v)$, $f(w,\mathbf v) < 0$ for all $w \in V_\alpha(\mathbf v) \setminus \mathbf v$, $|\beta^K_w - (1 - d(\mathbf v,w)/\alpha)| = O(1/\ln K)$ for all $w \in V_\alpha(\mathbf v)$, and $\beta^K_w = 0$ for all $w \notin V_\alpha(\mathbf v)$ once $K$ is large.

**Theorem.** Start from an asymptotic ESC $\mathbf{v}$ with $L(\mathbf v) < \infty$ (that is, $V_{\mathrm{mut}}(\mathbf v) \ne \emptyset$) and let $T^K_{\mathrm{fix}} := \inf\{t \ge 0 : \beta^K_w(t) \ge 1/\alpha \text{ for some } w \notin V_\alpha(\mathbf{v})\}$, the first time some trait outside $V_\alpha(\mathbf{v})$ reaches size of order $K^{1/\alpha}$. There are $\varepsilon_0, c > 0$ such that for $0 < \varepsilon < \varepsilon_0$ there are exponential variables $E_\pm(\varepsilon)$ with rates $R(\mathbf{v})(1 \pm c\varepsilon)$ satisfying

$$\liminf_{K\to\infty}\mathbb{P}\big(E_-(\varepsilon) \le T^K_{\mathrm{fix}}\,K\mu_K^{L(\mathbf{v})} \le E_+(\varepsilon)\big) \ge 1 - c\varepsilon,$$

and the trait triggering $T^K_{\mathrm{fix}}$ is $w$ with limiting probability $R(\mathbf{v},w)/R(\mathbf{v})$ for $w \in V_{\mathrm{mut}}(\mathbf{v})$ (zero otherwise).

## Depends on

- [Invasion Fitness](../../../../adaptive-walk-invasion/invasion-fitness.md)

## Proof depends on

- [Piecewise affine limit of log population sizes under power-law mutation](../../../../replicator-dynamics/evolutionary-game-and-replicator-dynamics/power-law-mutation-rates-in-individual-based-models/piecewise-affine-limit-of-log-population-sizes-under-power-law-mutation.md)

## Sources

- Manuel Esser and Anna Kraut, "A general multi-scale description of metastable adaptive motion across fitness valleys", Journal of Mathematical Biology 89 (2024), 46, <https://doi.org/10.1007/s00285-024-02143-3>; numbering as in arXiv:2112.12675: Definitions 2.1–2.6, the path-rate and exit-rate equations of Section 2, and Theorem 2.7 (Theorem 7 in the journal numbering).

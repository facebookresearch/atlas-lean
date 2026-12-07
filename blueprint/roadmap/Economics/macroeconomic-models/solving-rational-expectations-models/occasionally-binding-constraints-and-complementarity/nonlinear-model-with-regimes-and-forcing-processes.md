# Nonlinear model with regimes and forcing processes

This page records the general set-up of the source's online Appendix F, which applies to any nonlinear dynamic model.

**Notation.** For $h : A^J \to B$ with $A, B$ subsets of Euclidean spaces, $\lVert h\rVert_\infty = \sup\lVert h(a_1, \dots, a_J)\rVert_2$, and $L(h)$ is its Lipschitz modulus with
respect to $\max_j\lVert a_j - a^*_j\rVert_2$. For indexed families, both are suprema over the indices.

**Shocks and regimes.**

- Endogenous variables $x_t \in \mathcal X \subseteq \mathbb R^n$; i.i.d. shocks $\varepsilon_t \in \mathcal E \subseteq \mathbb R^m$ with $0 \in \mathcal E$, equal to $0$ with probability $1 - \sigma$ and drawn from a
    probability measure $p$ on $\mathcal E$ with probability $\sigma$.

- A set $K$ of regimes, finite or countably infinite, with the regime $k_t$ and the time $s_t \in \mathbb N_+$ spent in it ($s_t = 1$ in the first period of a regime).
- With probability $1 - \delta$ the regime is unchanged. With probability $\delta$ a transition shock hits, and the economy moves from $k$ to $l$ with
    probability $\omega_{k,l,s_t,\varepsilon_t}(x_{t-1})$; the rows sum to $1$, a move to the same regime resets the clock, each $\omega_{k,l,s,e} : \mathcal X \to [0, 1]$ is
    Lipschitz, and

    $$L_\Sigma(\omega) = \sup_{k\in K,\,s\in\mathbb N_+,\,e\in\mathcal E}\ \sum_{l\in K}L(\omega_{k,l,s,e}) < \infty .$$

**Equations and policy functions.**

- The model's equations are $0 = \mathbb E_t f_{k_t,s_t,\varepsilon_t}(x_{t-1}, x_t, x_{t+1})$, with each $f_{k,s,e} : \mathcal X^3 \to \mathbb R^n$ Lipschitz and $L(f) < \infty$.
- Policy functions $g^{(\sigma,\delta)}_{k,s,e} : \mathcal D_{k,s} \to \mathcal X$ give $x_t = g^{(\sigma,\delta)}_{k_t,s_t,\varepsilon_t}(x_{t-1})$, on domains $\mathcal D_{k,s} \subseteq \mathcal X$ independent of $(\sigma, \delta)$.
    The perfect-foresight policy function $g^* = g^{(0,0)}$ is known.

- There is $\zeta > 0$ such that, with $\mathcal B$ the closed unit ball, for all $k, l, s, e$

    $$g^*_{k,s,e}(\mathcal D_{k,s}) + \zeta\mathcal B \subseteq \mathcal D_{k,s+1} \cap \mathcal D_{l,1} .$$

    The policy functions sought satisfy $\lVert g^{(\sigma,\delta)} - g^*\rVert_\infty \le \zeta$ and $L(g^{(\sigma,\delta)}) < \infty$, and there are $A^{(\sigma,\delta)}, B^{(\sigma,\delta)} > 0$ with

    $$\lVert g^{(\sigma,\delta)}_{k,s+1,e}(x) - g^{(\sigma,\delta)}_{k,s+1,0}(x)\rVert_2 \le A^{(\sigma,\delta)},\qquad \lVert g^{(\sigma,\delta)}_{l,1,e}(x) - g^{(\sigma,\delta)}_{k,s+1,e}(x)\rVert_2 \le B^{(\sigma,\delta)}$$

    for all $k, l, s, e$ and $x \in \mathcal D_{k,s+1}$.

- *Solution.* Writing $g$ for $g^{(\sigma,\delta)}$ and $y = g_{k,s,e}(x)$, a solution satisfies, for all $k, s, e$ and $x \in \mathcal D_{k,s}$, the source's equation (11):

    $$0 = (1 - \delta)(1 - \sigma)f_{k,s,e}(x, y, g_{k,s+1,0}(y)) + (1 - \delta)\sigma\int_{\mathcal E}f_{k,s,e}(x, y, g_{k,s+1,\varepsilon}(y))\,dp(\varepsilon)$$

    $$+\ \delta(1 - \sigma)\sum_{l\in K}\omega_{k,l,s,e}(x)f_{k,s,e}(x, y, g_{l,1,0}(y)) + \delta\sigma\sum_{l\in K}\omega_{k,l,s,e}(x)\int_{\mathcal E}f_{k,s,e}(x, y, g_{l,1,\varepsilon}(y))\,dp(\varepsilon) .$$

    At $\sigma = \delta = 0$ this is the perfect-foresight equation (12), $0 = f_{k,s,e}(x, y, g^*_{k,s+1,0}(y))$ with $y = g^*_{k,s,e}(x)$.

**Forcing processes.** There is $\lambda > 0$ such that for every sequence $\eta = (\eta_s)_{s\ge1}$ in $\mathbb R^n$ with $\lVert\eta\rVert_\infty \le \lambda$ a modified perfect-foresight
policy function $g^{*(\eta)}$ is known, with $g^{*(0)} = g^*$ and, for all $k, s, e$ and $x \in \mathcal D_{k,s}$, writing $y = g^{*(\eta)}_{k,s,e}(x)$ and $R$ for the shift $(R\eta)_s = \eta_{s+1}$,

$$\eta_1 = f_{k,s,e}\bigl(x, y, g^{*(R\eta)}_{k,s+1,0}(y)\bigr) .$$

Let $\mathcal P^{(\eta)}_{k,s,e}(x)$ be the resulting perfect-foresight path,

$$\mathcal P^{(\eta)}_{k,s,e}(x) = \bigl(g^{*(\eta)}_{k,s,e}(x),\ g^{*(R\eta)}_{k,s+1,0}(g^{*(\eta)}_{k,s,e}(x)),\ \dots\bigr).$$

There are $C, D > 0$ with

$$\lVert\mathcal P^{(\eta_1)}_{k,s,e}(x) - \mathcal P^{(\eta_2)}_{k,s,e}(x)\rVert_\infty \le C\lVert\eta_1 - \eta_2\rVert_\infty,\qquad \lVert\mathcal P^{(\eta)}_{k,s,e}(x_1) - \mathcal P^{(\eta)}_{k,s,e}(x_2)\rVert_\infty \le D\lVert x_1 - x_2\rVert_2$$

for all $k, s, e$, all $x, x_1, x_2 \in \mathcal D_{k,s}$ and all $\eta, \eta_1, \eta_2$ with sup norm at most $\lambda$.

The source states these as the conditions of its Theorem 3. Its remarks on when they hold, for linear models and for otherwise linear models
with an occasionally binding constraint, and its examples in Appendix F.1 are not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Appendix F, equations (11)–(12) and the conditions before Theorem 3 (Restated) (appendix pp.45–50).

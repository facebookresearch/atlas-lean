# Consistent price systems push expected payoffs up to the concave envelope

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $(0, \infty)$-valued process with [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md), let $g : (0, \infty) \to \mathbb R$ be lower semicontinuous and bounded from below, and let $\hat g$ be its concave envelope, the smallest concave function $(0, \infty) \to (-\infty, \infty]$ with $\hat g \ge g$. For $\varepsilon > 0$ let $\mathcal Z_\varepsilon$ be the set of pairs $(\tilde S, \tilde P)$ of a probability $\tilde P \ll P$ and a $\tilde P$-martingale $\tilde S$ with $1 - \varepsilon \le \tilde S_t / S_t \le 1 + \varepsilon$ $\tilde P$-almost surely for all $t \in [0, T]$, and let $\mathcal P_\varepsilon$ be the set of $\tilde P$ for which some $\tilde S$ has $(\tilde S, \tilde P) \in \mathcal Z_\varepsilon$. Then

$$\lim_{\varepsilon \downarrow 0} \sup_{\tilde P \in \mathcal P_\varepsilon} E_{\tilde P}[g(S_T)] \ge \hat g(S_0),$$

where the limit exists in $(-\infty, \infty]$ because $\mathcal P_\varepsilon$ shrinks as $\varepsilon$ decreases.

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Martingale measures concentrating a random walk with retirement on two levels](../consistent-price-systems-and-face-lifting/two-point-martingale-measures-for-random-walks-with-retirement.md)
- [Random walk with retirement](../consistent-price-systems-and-face-lifting/random-walk-with-retirement.md)
- [Positive step probabilities under conditional full support](../consistent-price-systems-and-face-lifting/positive-step-probabilities-under-conditional-full-support.md)
- [Conditional full support gives consistent price systems for one risky asset](../consistent-price-systems-and-face-lifting/conditional-full-support-gives-consistent-prices.md)
- [Equivalent conditions for uniform integrability of a martingale](../../../../../Probability/martingales/martingale-convergence-theorems/uniform-integrable-tfae-2.md)
- [Carathéodory's convexity theorem](../../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/caratheodory-convexity-theorem.md)

## Proof

Fix a real number $c < \hat g(S_0)$. For $0 < u < v$ and $x \in [u, v]$ write $w_{u,v}(x) = g(u) \frac{v - x}{v - u} + g(v) \frac{x - u}{v - u}$.

1. *Two points.* The function

    $$h(x) = \sup\{y : (x, y) \in \operatorname{conv} \operatorname{graph}(g)\}$$

    is concave, as the upper boundary of a convex set, and $g \le h \le \hat g$; so $h = \hat g$ and some point $(S_0, y)$ with $y > c$ lies in the convex hull of the graph of $g$. By [Carathéodory's theorem](../../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/caratheodory-convexity-theorem.md) in $\mathbb R^2$, it lies in a triangle, segment or point with vertices on the graph. The vertical line through $S_0$ meets that set in a segment whose upper endpoint lies on an edge or vertex, so there are $u \le S_0 \le v$ on the graph's abscissas with $u < v$ and $w_{u,v}(S_0) > c$, or $g(S_0) > c$. In the second case, or if $u = S_0$ or $v = S_0$, lower semicontinuity of $g$ at $S_0$ gives $u' < S_0 < v'$ close to $S_0$ with $g(u'), g(v') > c$, hence $w_{u',v'}(S_0) > c$. So there are $0 < u < S_0 < v$ with $w_{u,v}(S_0) > c$.

2. *Margins.* Choose $\delta > 0$ with $w_{u,v}(S_0) > c + \delta$. Since $w_{u,v}$ is affine and $g$ is lower semicontinuous, there is $\kappa > 0$ with $w_{u,v}(x) > c + \delta$ for $x / S_0 \in ((1 + \kappa)^{-1}, 1 + \kappa)$, $g \ge g(u) - \delta/2$ on $(u/(1 + \kappa), u(1 + \kappa))$ and $g \ge g(v) - \delta/2$ on $(v/(1 + \kappa), v(1 + \kappa))$.
3. *A two-level price system.* Let $\varepsilon > 0$ and choose an integer $N \ge 2$ such that $1 + \varepsilon' = (v/u)^{1/N}$ satisfies $1 + \varepsilon' < \min\{S_0/u, v/S_0\}$, $(1 + \varepsilon')^2 < 1 + \kappa$, $(1 + \varepsilon')^4 \le 1 + \varepsilon$ and $(1 + \varepsilon')^{-4} \ge 1 - \varepsilon$. Build the stopping times $\tau_n$ and steps $R_n$ from $S$ with ratio $a = 1 + \varepsilon'$ as in the proof of [the one-asset theorem](../consistent-price-systems-and-face-lifting/conditional-full-support-gives-consistent-prices.md); by its steps 1 and 2 they satisfy the conditions of a random walk with retirement for $\mathcal G_n = \mathcal F_{\tau_n}$. The two-level lemma with this $N$ gives $X_0 \in (S_0/a, S_0 a)$ and $Q \ll P$ under which $X_n = X_0 a^{\sum_{i \le n} R_i}$ is a $(\mathcal G_n)$-martingale, $0 < X_n \le v$, and $X_\infty \in \{u, v\}$ with $Q(X_\infty = v) = (X_0 - u)/(v - u)$, $Q(X_\infty = u) = (v - X_0)/(v - u)$. Being bounded, $X$ is uniformly integrable and $X_n = E_Q[X_\infty \mid \mathcal G_n]$. Here $X_n = (X_0 / S_0) S_{\tau_n}$ on $\{\tau_n < T\}$, so steps 4 and 5 of that proof, applied to $\tilde S_t = E_Q[X_\infty \mid \mathcal F_t]$, give $a^{-4} \le \tilde S_t / S_t \le a^4$ $Q$-almost surely, and $(\tilde S, Q) \in \mathcal Z_\varepsilon$. Also $X_\infty / S_T \in [a^{-2}, a^2]$, by step 1 of that proof and $X_0 / S_0 \in (a^{-1}, a)$.
4. *The expectation.* On $\{X_\infty = u\}$, $S_T \in (u/(1 + \kappa), u(1 + \kappa))$, so $g(S_T) \ge g(u) - \delta/2$; likewise on $\{X_\infty = v\}$. Since $g$ is bounded below, $E_Q[g(S_T)]$ is defined, and

    $$E_Q[g(S_T)] \ge \Bigl(g(u) - \frac\delta2\Bigr) \frac{v - X_0}{v - u} + \Bigl(g(v) - \frac\delta2\Bigr) \frac{X_0 - u}{v - u} = w_{u,v}(X_0) - \frac\delta2 > c .$$

So $\sup_{\tilde P \in \mathcal P_\varepsilon} E_{\tilde P}[g(S_T)] > c$ for every $\varepsilon > 0$, and the limit is at least $c$. As $c < \hat g(S_0)$ was arbitrary, the limit is at least $\hat g(S_0)$.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Proposition 2.21 and its proof, with the set $\mathcal Z_\varepsilon$ from the proof of Theorem 1.3.

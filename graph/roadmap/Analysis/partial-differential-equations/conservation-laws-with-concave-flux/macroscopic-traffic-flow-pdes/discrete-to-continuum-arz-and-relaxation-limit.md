# Many-particle approximation of the Aw–Rascle–Zhang system

Dyadic many-particle Follow-the-Leader approximations, in which each vehicle carries its own Lagrangian marker, converge along a subsequence to a weak solution of the Aw–Rascle–Zhang system written in the Riemann-invariant coordinates $(v, w)$, vacuum included.

Let $p \in C^0([0, \infty)) \cap C^2((0, \infty))$ satisfy $p(0^+) = 0$, $p'(\rho) > 0$ and $2 p'(\rho) + \rho\, p''(\rho) > 0$ for $\rho > 0$. Let $W = \{(v, w) \in [0, \infty)^2 : v \le w\}$ and, for $(v, w) \in W$, $\rho = p^{-1}(w - v)$. Given $(\bar{v}, \bar{w}) \in L^\infty(\mathbb{R}; W)$, a **weak solution** of the ARZ system with this initial datum is a function $(v, w) \in L^\infty(\mathbb{R}^+ \times \mathbb{R}; W) \cap C^0(\mathbb{R}^+; L^1_{\mathrm{loc}}(\mathbb{R}; W))$ with $(v, w)(0, x) = (\bar{v}, \bar{w})(x)$ for a.e. $x$ and

$$
\int_{\mathbb{R}^+} \int_{\mathbb{R}} p^{-1}(w - v)\, (\varphi_t + v\, \varphi_x) \begin{pmatrix} 1 \\ w \end{pmatrix} dx\, dt = \begin{pmatrix} 0 \\ 0 \end{pmatrix} \qquad \text{for every } \varphi \in C^\infty_c((0, \infty) \times \mathbb{R}).
$$

Let $(\bar{v}, \bar{w}) \in \mathrm{BV}(\mathbb{R}; W)$ be such that $\bar{\rho} = p^{-1}(\bar{w} - \bar{v})$ belongs to $L^1(\mathbb{R}; [0, \infty))$ and has compact support, with convex hull $[\bar{x}_{\min}, \bar{x}_{\max}]$ and $M = \int_{\mathbb{R}} \bar{\rho} > 0$. For $n \in \mathbb{N}$ let $N_n = 2^n$, $\kappa_n = 2^{-n} M$, $\bar{x}^n_0 = \bar{x}_{\min}$, $\bar{x}^n_i = \sup\{x : \int_{\bar{x}^n_{i-1}}^{x} \bar{\rho} < \kappa_n\}$ for $1 \le i \le N_n$, and $\bar{w}^n_i = \operatorname{ess\,sup}_{[\bar{x}^n_i, \bar{x}^n_{i+1}]} \bar{w}$ for $0 \le i \le N_n - 1$. Let $(x^n_i)$ solve

$$
\dot{x}^n_{N_n} = \bar{w}^n_{N_n - 1}, \qquad \dot{x}^n_i = \bar{w}^n_i - p\!\left(\frac{\kappa_n}{x^n_{i+1} - x^n_i}\right) \quad (0 \le i \le N_n - 1), \qquad x^n_i(0) = \bar{x}^n_i,
$$

and let $W^n$ and $V^n$ be the piecewise-constant functions equal to $\bar{w}^n_i$ and to $\bar{w}^n_i - p(\kappa_n / (x^n_{i+1} - x^n_i))$ on $[x^n_i(t), x^n_{i+1}(t))$, both equal to $\bar{w}^n_0$ on $(-\infty, x^n_0(t))$ and to $\bar{w}^n_{N_n - 1}$ on $[x^n_{N_n}(t), \infty)$. Then a subsequence of $(V^n, W^n)$ converges in $L^1_{\mathrm{loc}}(\mathbb{R}^+ \times \mathbb{R}; W)$, as $n \to \infty$, to a weak solution of the ARZ system with initial datum $(\bar{v}, \bar{w})$.

## Depends on

- [Aw–Rascle–Zhang second-order traffic system](aw-rascle-zhang-second-order-traffic-system.md)

## Proof depends on

- [Aw–Rascle–Zhang second-order traffic system](aw-rascle-zhang-second-order-traffic-system.md)
- [Discrete maximum principle and total-variation bound for the Follow-the-Leader model](ftl-discrete-maximum-principle-and-bv-bounds.md)
- [Micro-to-macro convergence of Follow-the-Leader dynamics to the LWR equation](ftl-micro-to-macro-convergence-to-lwr.md)

## Expansion

A full expansion splits this node into: (1) the discrete maximum principle for the multi-population Follow-the-Leader system (Di Francesco–Fagioli–Rosini, Lemma 3); (2) uniform total-variation, $L^\infty$ and $L^1$-in-time bounds for $W^n$ and $V^n$ (Propositions 1 and 2); (3) compactness of $\rho^n = p^{-1}(W^n - V^n)$ (Lemma 4) and passage to the limit in the weak formulation (proof of Theorem 5).

## Sources

- [M. Di Francesco, S. Fagioli, and M. D. Rosini, Many particle approximation of the Aw–Rascle–Zhang second order model for vehicular traffic, *Math. Biosci. Eng.* 14 (2017), 127–141](https://doi.org/10.3934/mbe.2017009), Section 2.1 (eq. (5), Definition 2), Lemma 3, Section 3 (eqs. (10)–(17), Propositions 1–2, Lemma 4) and Theorem 5 (numbering of arXiv:1511.02700v3).

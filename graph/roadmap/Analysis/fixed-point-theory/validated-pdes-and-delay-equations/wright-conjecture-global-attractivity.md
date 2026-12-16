# Wright's conjecture: global attractivity of zero for α ≤ π/2

For every parameter value $0 < \alpha \le \pi/2$, every solution of Wright's delay equation that starts above $-1$ converges to the zero equilibrium; this settles Wright's conjecture of 1955, with a computer-assisted analysis near the Hopf bifurcation at $\alpha = \pi/2$.

**Theorem (van den Berg–Jaquette, Theorem 1.5).** Let $0 < \alpha \le \pi/2$. For every continuous history $\varphi : [-1, 0] \to \mathbb R$ with $\varphi(t) > -1$ for all $t \in [-1, 0]$, the [solution](../../ordinary-differential-equations/delay-differential-equations/is-delay-solution.md) $y$ of Wright's equation

$$
y'(t) = -\alpha \, y(t - 1) \, [1 + y(t)] \qquad (t \ge 0)
$$

with $y = \varphi$ on $[-1, 0]$, continuous on $[-1, \infty)$ and satisfying the equation for every $t \ge 0$ with the right derivative at each $t \ge 0$ (in particular the right derivative at $t = 0$, where $\varphi$ need not be differentiable), satisfies $y(t) \to 0$ as $t \to \infty$. That is, the zero solution attracts every solution with history above $-1$.

## Depends on

- [Solution of a delay differential equation with discrete delays](../../ordinary-differential-equations/delay-differential-equations/is-delay-solution.md)

## Proof depends on

- [Slowly oscillating periodic solution of Wright's equation](slowly-oscillating-periodic-solution-of-wright.md)
- [Fourier formulation of periodic solutions of Wright's equation](fourier-formulation-of-wright-periodic-solutions.md)

## Remarks

The source's claims beyond the statement above. The source recalls that each continuous history on $[-1, 0]$ gives a unique solution for all $t > 0$, that solutions cannot cross the equilibrium $-1$ and stay bounded as $t \to \infty$ when they lie above it, and that Wright proved the theorem for $\alpha \le 3/2$; it restricts attention to solutions above $-1$. Theorem 4.7 shows that the branch of SOPS born at $\alpha = \pi/2$ has no fold or secondary bifurcation for $\alpha \in (\pi/2, \pi/2 + 6.830 \times 10^{-3}]$, and Corollary 4.8 combines this with the [no-fold result up to α = 2.3](no-fold-on-wright-hopf-branch-up-to-2-3.md), with uniqueness of the SOPS for $\alpha \in [1.94, 6.00]$ cited from a work of Jaquette, Lessard and Mischaikow then in preparation, and with Xie's large-$\alpha$ result to conclude that the Hopf branch has no folds or secondary bifurcations for any $\alpha > \pi/2$ (Theorem 1.7). The uniqueness theorem those authors published, for $\alpha \in [1.9, 6.0]$, is stated separately as [uniqueness for α in [1.9, 6]](unique-wright-sops-for-alpha-in-1-9-to-6.md). Theorem 4.10 shows that for each $\alpha \in (\pi/2, \pi/2 + 5.53 \times 10^{-3}]$ there is at most one nonconstant periodic solution, up to time translation, whose fundamental frequency $\omega$ (minimal period $2\pi/\omega$) satisfies $|\omega - \pi/2| \le 0.0924$ and with $\|y'\|_{L^2([0, 2\pi/\omega])} \le 0.302$.

## Expansion

A full expansion follows Section 4: (1) the equivalence, credited to Bánhelyi, Csendes, Krisztin and Neumaier (Theorem 1.4, from their Theorem 3.1), that the zero solution is globally attracting exactly when Wright's equation has no SOPS; (2) the exclusion of SOPS for $\alpha \le \pi/2$ outside $\alpha \in [1.5706, \pi/2]$ and of SOPS with $\|y\|_\infty > \mu := e^{0.04} - 1$ there, which the source credits to that work and to Wright (Proposition 4.2); (3) a priori bounds on the frequency and the Fourier coefficients of a small SOPS (Lemmas 4.1 and 4.3–4.5), placing it as a zero of the rescaled map $F(\alpha, \omega, c)$ of Section 2 in an explicit set; (4) the Newton–Kantorovich-type contraction of Section 3 (Definition 3.3, Theorem 3.7, Corollaries 3.9 and 3.13), with the large isolating balls of Proposition 3.10(a) and the tight enclosures of Proposition 3.15, which shows that every such zero lies on the Hopf branch with $\alpha > \pi/2$; and (5) Theorem 4.6, that there is no SOPS for $\alpha \in [0, \pi/2]$, which with step (1) gives the theorem.

## Sources

- J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*, J. Differential Equations 264(12) (2018), 7412–7462; locators as in the author copy [arXiv:1704.00029v1](https://arxiv.org/abs/1704.00029v1), dated March 31, 2017: Section 1, Eq. (1.1), Conjecture 1.1, Definition 1.2, Theorems 1.4, 1.5 and 1.7; Section 3, Definition 3.3, Theorem 3.7, Corollaries 3.9 and 3.13 and Propositions 3.10 and 3.15; Section 4, Proposition 4.2, Lemmas 4.1 and 4.3–4.5, Theorems 4.6, 4.7 and 4.10 and Corollary 4.8.

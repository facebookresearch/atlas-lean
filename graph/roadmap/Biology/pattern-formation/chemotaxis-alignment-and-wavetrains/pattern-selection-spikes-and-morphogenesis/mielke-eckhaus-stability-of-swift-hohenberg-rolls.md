# Mielke's theorem on the Eckhaus stability band of Swift-Hohenberg roll solutions

Near onset, Swift–Hohenberg rolls of wavenumber $k = 1 + \varepsilon\kappa$ exist for $(1-k^2)^2 < \varepsilon^2$; within this existence band they are spectrally stable for $\lvert\kappa\rvert < 1/(2\sqrt3)$ and unstable for $\lvert\kappa\rvert > 1/(2\sqrt3)$, up to $O(\varepsilon)$ corrections.

Let $0 < \varepsilon \le 1$ and consider $\partial_t u = -(1 + \partial_x^2)^2 u + \varepsilon^2 u - u^3$ on $\mathbb{R}$. For small $\varepsilon$, even roll solutions $u_{\varepsilon,k}$, periodic with wavenumber $k$, bifurcate from $u = 0$ exactly when $(1 - k^2)^2 < \varepsilon^2$; writing $k = 1 + \varepsilon\kappa$, their amplitude is $u_{\varepsilon,k} = 2\varepsilon\sqrt{(1 - 4\kappa^2)/3}\cos(kx) + O(\varepsilon^2)$, uniformly for $\lvert\kappa\rvert \le \kappa_0$ for each fixed $\kappa_0 < 1/2$. Spectral stability means that the Bloch spectrum of the linearization in $L^2(\mathbb{R})$ lies in $\{\operatorname{Re}\lambda < 0\} \cup \{0\}$, with the critical curve touching $0$ quadratically.

**Theorem (Mielke 1997).** Under the hypotheses above there exist $\varepsilon_0, C > 0$ such that for $0 < \varepsilon < \varepsilon_0$ and every $k$ with $(1 - k^2)^2 < \varepsilon^2$, writing $\kappa = (k - 1)/\varepsilon$,

$$
\lvert\kappa\rvert < \tfrac{1}{2\sqrt3} - C\varepsilon \ \Longrightarrow \ u_{\varepsilon,k} \text{ spectrally stable}, \qquad \lvert\kappa\rvert > \tfrac{1}{2\sqrt3} + C\varepsilon \ \Longrightarrow \ u_{\varepsilon,k} \text{ unstable} .
$$

The threshold $1 - 12\kappa^2 = 0$ is the Eckhaus boundary of the Ginzburg–Landau equation $\partial_T A = 4\partial_X^2 A + A - 3\lvert A\rvert^2 A$. Wavenumbers with $(1 - k^2)^2 \ge \varepsilon^2$ carry no roll at all, even though $\lvert\kappa\rvert$ may be below $1/2$ there.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bifurcation of the roll family, its existence band and its Ginzburg–Landau approximation
2. Bloch-wave decomposition of the linearization around the rolls
3. Perturbation analysis of the critical Bloch curve and the Eckhaus threshold within the existence band

## Sources

- [A. Mielke, *Instability and Stability of Rolls in the Swift-Hohenberg Equation*, Comm. Math. Phys. 189 (1997), 829-853](https://doi.org/10.1007/s002200050230)

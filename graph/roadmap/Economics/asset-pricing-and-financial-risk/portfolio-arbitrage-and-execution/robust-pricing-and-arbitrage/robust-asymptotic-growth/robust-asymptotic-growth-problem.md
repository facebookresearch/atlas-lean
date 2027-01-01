# Robust asymptotic growth problem

Let $E \subseteq \mathbb R^d$, with $d\ge1$, be open and connected and $c : E \to \mathbb R^{d \times d}$ satisfy the *standing assumption*: each $c(x)$ is symmetric and strictly positive definite, each $c_{ij}$ is locally $C^{2,\alpha}$ on $E$ for some $\alpha \in (0, 1]$, and $E = \bigcup_n E_n$ for bounded open connected $E_n$ with $C^{2,\alpha}$ boundaries and $\bar E_n \subset E_{n+1}$.

- Write $L f = \frac12\sum_{i,j} c_{ij}\,\partial^2_{ij} f$. On the space $\Omega$ of continuous paths in the one-point compactification $E\cup\{\triangle\}$, let $X$ be the coordinate process and $\tau_n=\inf\{t\ge0:X_t\notin E_n\}$. Paths stay at $\triangle$ after the explosion time $\zeta=\lim_n\tau_n$. Use the right-continuous enlargement $\mathcal F_t=\bigcap_{u>t}\sigma(X_s:0\le s\le u)$ of the raw coordinate filtration. For $x\in E$, the generalized martingale problem for $L$ has a unique probability law $Q_x$: under $Q_x$, $X_0=x$ almost surely and for every $n$ and $f\in C^2(E)$ the process

    $$f(X_{t\wedge\tau_n})-\int_0^{t\wedge\tau_n} Lf(X_s)\,ds,\qquad t\ge0,$$

    is a martingale for $(\mathcal F_t)$. Fix $x_0\in E$ and put $Q=Q_{x_0}$.
- $\Pi$ is the set of probability measures $P$ on $\Omega$ with $P|_{\mathcal F_t} \ll Q|_{\mathcal F_t}$ for all $t \ge 0$ and $P[\zeta < \infty] = 0$.
- For an adapted process $\xi$ and $P \in \Pi$, $P\text{-}\liminf_{t \to \infty}\xi_t$ is the $P$-essential supremum of the $\mathcal F$-measurable $\chi$ with $\lim_{t \to \infty} P[\xi_t \ge \chi] = 1$. If $P[\xi_t > 0] = 1$ for all $t$, the *asymptotic growth rate* is

    $$g(\xi; P) = \sup\{\gamma \in \mathbb R : P\text{-}\liminf_{t \to \infty} t^{-1}\log\xi_t \ge \gamma \ P\text{-almost surely}\}.$$

- $\mathcal V$ is the set of wealth processes $V^\vartheta = 1 + \int_0^\cdot \vartheta_t'\,dX_t$, for predictable $X$-integrable $\vartheta$ under $Q$, with $V^\vartheta \ge 0$ up to $Q$-evanescence.
- For $\lambda \in \mathbb R$, $\mathcal H_\lambda$ is the set of $\eta \in C^2(E)$ with $L\eta = -\lambda\eta$ and $\eta > 0$, and $\lambda^* = \sup\{\lambda : \mathcal H_\lambda \ne \emptyset\}$ is the *generalized principal eigenvalue*; $\eta^*$ denotes an element of $\mathcal H_{\lambda^*}$ with $\eta^*(x_0) = 1$, and

    $$\Pi^* = \{P \in \Pi : P\text{-}\liminf_{t \to \infty} t^{-1}\log\eta^*(X_t) \ge 0 \ P\text{-almost surely}\}.$$

## Sources

- C. Kardaras and S. Robertson, "Robust maximization of asymptotic growth", *The Annals of Applied Probability* 22(4):1576–1610, 2012, <https://doi.org/10.1214/11-AAP802>, read from the IMS electronic reprint arXiv:1005.3454v4, which differs from the original only in pagination and typographic detail: Section 1, Assumption 1.1, the generalized martingale problem of Section 1.1, (1.2), the definitions of Section 1.2 and 1.3, and (1.4)–(1.6); Section 2, the definition of $\Pi^*$ in Theorem 2.1.

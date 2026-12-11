# Finite-dimensional interpolation reduction of PEP

Replacing the functional constraint $f \in \mathcal{F}$ in a Performance Estimation Problem by necessary and sufficient $\mathcal{F}$-interpolation conditions on the finite index set $I = \{0, 1, \dots, N, \star\}$ yields an equivalent finite-dimensional optimization problem with the exact same optimal value.

Let $H$ be a real Hilbert space, let $\mathcal{F}$ be a class of functions on $H$ characterized on finite sets by interpolation conditions $\mathcal{C}_{\mathcal{F}}(S)$, and let $\mathcal{M}$ be an $N$-step first-order method whose trajectory depends only on the finite oracle transcript $S = \{(x_i, g_i, f_i)\}_{i \in I}$ with $I = \{0, 1, \dots, N, \star\}$ and $g_\star = 0$. Suppose the performance criterion $\mathcal{P}(S)$ and initial condition $\mathcal{I}(S) \le D$ ($D > 0$) depend only on $S$. Then

$$
w(\mathcal{M}, \mathcal{F}, N, D) = \sup_{\{(x_i, g_i, f_i)\}_{i \in I} \subset H \times H \times \mathbb{R}} \bigl\{\, \mathcal{P}(S) : \mathcal{C}_{\mathcal{F}}(S),\; x_k = \mathcal{M}_k(x_0, g_0, \dots, g_{k-1}),\; g_\star = 0,\; \mathcal{I}(S) \le D \,\bigr\}.
$$

Proof: if $(f, x_0, x_\star)$ is feasible for the infinite-dimensional PEP, then setting $f_i := f(x_i)$ and $g_i \in \partial f(x_i)$ (with $g_\star = 0 \in \partial f(x_\star)$) yields a finite tuple $S$ that satisfies $\mathcal{C}_{\mathcal{F}}(S)$ by necessity of the interpolation conditions, with the same objective value $\mathcal{P}(S)$. Conversely, if a finite tuple $S$ satisfies $\mathcal{C}_{\mathcal{F}}(S)$ together with the algorithm relations and $g_\star = 0$, sufficiency of the interpolation conditions supplies a function $f \in \mathcal{F}$ with $f(x_i) = f_i$ and $g_i \in \partial f(x_i)$ for every $i \in I$; thus $(f, x_0, x_\star)$ is feasible for the original PEP with the identical performance value. In particular, for $\mathcal{F} = \mathcal{F}_{\mu, L}(H)$ ($0 \le \mu < L < \infty$), this reduction is exact with no relaxation gap.

## Depends on

- [The Performance Estimation Problem](performance-estimation-problem.md)
- [Exact interpolability by a function class](../function-and-operator-interpolation/function-class-interpolability.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Proof depends on

- [The Performance Estimation Problem](performance-estimation-problem.md)
- [Exact interpolability by a function class](../function-and-operator-interpolation/function-class-interpolability.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3.1 and Proposition 1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Section 2, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).

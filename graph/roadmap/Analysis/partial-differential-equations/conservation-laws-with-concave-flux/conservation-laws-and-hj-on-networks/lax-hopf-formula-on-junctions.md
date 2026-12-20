# Optimal-control representation of flux-limited solutions on a junction

The value function of an optimal control problem whose trajectories run along the branches of a junction and may stop at the junction point solves a Hamilton–Jacobi equation with a time-dependent flux limiter, and it is the unique solution when the dynamics are Lipschitz in time.

Let $J = \bigcup_{i=1}^N J_i$ be a junction and $T > 0$. For $i = 0, \dots, N$ let $A_i$ be a compact metric space, with $A_0 \subset \mathbb{R}^{d_0}$. For $i = 1, \dots, N$ let $b_i, \ell_i : [0, T] \times J_i \times A_i \to \mathbb{R}$ be continuous and bounded, uniformly continuous in $(t, x)$ uniformly in $\alpha_i$, such that $\{(b_i(t, x, \alpha_i), \ell_i(t, x, \alpha_i)) : \alpha_i \in A_i\}$ is closed and convex and $\{b_i(t, x, \alpha_i) : \alpha_i \in A_i\} \supseteq [-\delta, \delta]$ for some $\delta > 0$ independent of $(t, x)$; let $b_0, \ell_0 : [0, T] \times A_0 \to \mathbb{R}$ be continuous and bounded. Set

$$
H_i(t, x, p) = \sup_{\alpha_i \in A_i} \bigl(b_i(t, x, \alpha_i)\, p - \ell_i(t, x, \alpha_i)\bigr),
$$

let $H_i^-(t, \cdot)$ be the nonincreasing part of $H_i(t, 0, \cdot)$, let $\mathcal{A}_0(t) = \max_i \min_{p} H_i(t, 0, p)$, let $H_0(t) = \sup\{-\ell_0(t, \alpha_0) : \alpha_0 \in A_0,\ b_0(t, \alpha_0) = 0\}$ (and $H_0(t) = -\infty$ if this set is empty), and assume that $\bar{H}_0(t) = \max(H_0(t), \mathcal{A}_0(t))$ is continuous on $[0, T]$. Let $b$, $\ell$ equal $b_i$, $\ell_i$ on $J_i \setminus \{0\}$ and $b_0$, $\ell_0$ at $0$, and let $u_0$ be globally Lipschitz on $J$. The **value function** is

$$
u(t, x) = \inf_{z \in J}\ \inf_{(X, \alpha)} \left\{ u_0(X(0)) + \int_0^t \ell\bigl(\tau, X(\tau), \alpha(\tau)\bigr)\, d\tau \right\},
$$

the inner infimum over Lipschitz $X : [0, t] \to J$ and measurable bounded controls $\alpha$ with $X(0) = z$, $X(t) = x$ and $\dot{X}(\tau) = b(\tau, X(\tau), \alpha(\tau))$ for a.e. $\tau$. Then:

1. (**Existence.**) $u$ is a flux-limited solution of $u_t + H_i(t, x, u_x) = 0$ on $(0, T) \times (J_i \setminus \{0\})$ and $u_t + \max\bigl(\bar{H}_0(t),\, \max_i H_i^-(t, \partial_i u)\bigr) = 0$ at $x = 0$, with $u(0, \cdot) = u_0$.
2. (**Uniqueness.**) If moreover each $b_i$ is Lipschitz continuous in $t$ uniformly in $(x, \alpha_i)$, then $u$ is the unique solution of this problem.

## Remarks

The source's claims beyond the statement above. Imbert–Monneau, Section 1.2, for convex Hamiltonians with different minimum values: "In such an optimal control framework, trajectories can stay for a while at the junction point. In this case, the running cost at the junction point equals $-\max_i(\min H_i)$. In this special case, the parameter $A$ consists in replacing the previous running cost at the junction point by $\min(-A, \min_i L_i(0))$."

## Depends on

- [Imbert–Monneau flux-limited viscosity solutions and comparison principle on junctions](imbert-monneau-flux-limited-hj-on-junctions.md)

## Proof depends on

- [Imbert–Monneau flux-limited viscosity solutions and comparison principle on junctions](imbert-monneau-flux-limited-hj-on-junctions.md)

## Sources

- [C. Imbert and R. Monneau, Flux-limited solutions for quasi-convex Hamilton–Jacobi equations on networks, *Ann. Sci. Éc. Norm. Supér.* (4) 50 (2017), 357–448](https://doi.org/10.24033/asens.2323), Section 6 (assumptions (6.1)–(6.6) and (6.12), Lemmas 6.1–6.2, the value function (6.8), Proposition 6.3 and Theorem 6.4) and Section 1.2 (numbering of arXiv:1306.2428v6, 2017).

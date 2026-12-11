# Existence of optimal controls for constrained Mayer problems in Wasserstein spaces

Bonnet–Frankowska prove that a constrained Mayer problem $\min \varphi(\mu(T))$ for a non-local continuity equation driven by closed-loop controls has an optimal trajectory–control pair, under Cauchy–Lipschitz bounds on the controlled velocity, convexity of the sets of admissible velocities, lower semicontinuity of $\varphi$ and closed constraints.

Let $d \ge 1$, $T > 0$, $p \in [1, +\infty)$, and let $\mathcal{P}_c(\mathbb{R}^d)$ be the compactly supported Borel probability measures, $M_1(\mu) = \int |x|\, d\mu(x)$ and $\mathcal{P}(K)$ the probability measures supported in $K$. Fix a final cost $\varphi : \mathcal{P}_c(\mathbb{R}^d) \to \mathbb{R}$, constraint sets $Q_T, \mathcal{K} \subset \mathcal{P}_1(\mathbb{R}^d)$, a compact metric space $(U, d_U)$, a non-local velocity field $v : [0, T] \times \mathcal{P}_c(\mathbb{R}^d) \times U \to C^0(\mathbb{R}^d, \mathbb{R}^d)$, an initial measure $\mu^0 \in \mathcal{P}_c(\mathbb{R}^d)$, and a closed set $\Omega \subset \{\omega \in C^0(\mathbb{R}^d, U) : \operatorname{Lip}(\omega(\cdot); \mathbb{R}^d) \le L_U\}$ for some $L_U > 0$. **Admissible controls** $\mathcal{U}$ are Carathéodory maps $u : [0, T] \times \mathbb{R}^d \to U$ with $u(t, \cdot) \in \Omega$ for almost every $t$. The problem is

$$
(P) \qquad \min_{u \in \mathcal{U}} \varphi(\mu(T)) \quad \text{s.t.} \quad \partial_t \mu(t) + \operatorname{div}\bigl(v(t, \mu(t), u(t, \cdot))\, \mu(t)\bigr) = 0, \quad \mu(0) = \mu^0, \quad \mu(T) \in Q_T, \quad \mu(t) \in \mathcal{K} \text{ for all } t \in [0, T],
$$

where the velocity at $(t, x)$ is $v(t, \mu(t), u(t, x))(x)$. The **admissible velocities** are $V(t, \mu) = \{v(t, \mu, \omega(\cdot))(\cdot) : \omega \in \Omega\} \subset C^0(\mathbb{R}^d, \mathbb{R}^d)$ (equations (67)–(68)).

**Hypotheses (OCP).** For every $R > 0$, with $K := B(0, R)$:

1. $t \mapsto v(t, \mu, u)(x)$ is $\mathcal{L}^1$-measurable, and there is $m(\cdot) \in L^1([0, T], \mathbb{R}_+)$ with $|v(t, \mu, u)(x)| \le m(t)(1 + |x| + M_1(\mu))$ for almost every $t$ and all $(\mu, u, x) \in \mathcal{P}_c(\mathbb{R}^d) \times U \times \mathbb{R}^d$; there are $l_K(\cdot), L_K(\cdot) \in L^1([0, T], \mathbb{R}_+)$ such that for almost every $t$, $|v(t, \mu, u_1)(x) - v(t, \mu, u_2)(y)| \le l_K(t)(|x - y| + d_U(u_1, u_2))$ for all $x, y \in K$, $u_1, u_2 \in U$, and $\|v(t, \mu, u)(\cdot) - v(t, \nu, u)(\cdot)\|_{C^0(K, \mathbb{R}^d)} \le L_K(t)\, W_p(\mu, \nu)$ for all $\mu, \nu \in \mathcal{P}(K)$, $u \in U$;
2. $V(t, \mu)$ is convex for almost every $t \in [0, T]$ and every $\mu \in \mathcal{P}_c(\mathbb{R}^d)$;
3. $\varphi$ is lower semicontinuous over $\mathcal{P}(K)$ in the $W_1$ metric;
4. $\mathcal{K}$ and $Q_T$ are closed in the $W_1$ topology.

**Theorem (Bonnet–Frankowska, Theorem 7).** Assume $(P)$ has at least one admissible trajectory–control pair. Under hypotheses (OCP), there exists an optimal trajectory–control pair $(\mu^*(\cdot), u^*(\cdot)) \in \mathrm{AC}([0, T], \mathcal{P}_c(\mathbb{R}^d)) \times \mathcal{U}$ for $(P)$.

## Remarks

The source's claims beyond the statement above. Remark 4 (Section 4): "Observe that the above definition of admissible controls is also adapted to the study of purely open-loop controls, i.e. controls which depend on time only and not on the space variable $x \in \mathbb{R}^d$." Remark 5: "When $\mathcal{U}$ consists of open-loop controls only, the Lipschitz continuity assumption on $u \in U \mapsto v(t, \mu, u) \in \mathbb{R}^d$ can be relaxed into a continuity assumption." Remark 1.1 of Bonnet–Frankowska (2022, Section 1) adds that Bolza problems "can be reduced to Mayer problems".

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the distances $W_p$ and $W_1$ in (OCP).

## Proof depends on

None.

## Sources

- [B. Bonnet and H. Frankowska, Differential inclusions in Wasserstein spaces: the Cauchy–Lipschitz framework, *J. Differential Equations* 271 (2021), 594–637](https://doi.org/10.1016/j.jde.2020.08.031), Section 4, problem $(P)$, equations (65)–(68), hypotheses (OCP), Remarks 4–5 and Theorem 7.
- [B. Bonnet and H. Frankowska, Semiconcavity and sensitivity analysis in mean-field optimal control and applications, *J. Math. Pures Appl.* 157 (2022), 282–345](https://doi.org/10.1016/j.matpur.2021.11.001), Section 1, Remark 1.1.

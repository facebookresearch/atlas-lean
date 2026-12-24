# ISS and KL Lyapunov stability in continuous time

This page asks when the Kullback–Leibler divergence to an interior state of the simplex is a local Lyapunov function for a continuous-time incentive dynamic, and what this gives for the stability of that state.

**Incentive dynamics.** On the simplex $\Delta_n = \{x \in \mathbb R^n : x_i \ge 0,\ \sum_i x_i = 1\}$, a game or evolutionary dynamic is described by an **incentive** $\varphi : \Delta_n \to \mathbb R^n$ through

$$x_i^{\Delta} = \varphi_i(x) - x_i\sum_{j=1}^n\varphi_j(x), \qquad i = 1,\dots,n,$$

where $x^\Delta$ is the time-scale (delta) derivative on a time scale $\mathbb T$. On $\mathbb T = \mathbb R$ it is $\dot x$, and on $\mathbb T = h\mathbb Z$, $0 < h \le 1$, it is $(x(t+h) - x(t))/h$. Examples: the replicator incentive $\varphi_i = x_i(f_i(x) - \bar f(x))$, where $f : \Delta_n \to \mathbb R^n$ is a fitness landscape and $\bar f(x) = \sum_j x_jf_j(x)$, the best-reply incentive $\varphi_i = BR_i(x) - x_i$, and the logit incentive. For instance, $\varphi_i = x_if_i(x)/\bar f(x)$ with $\bar f > 0$ gives the continuous replicator equation (up to velocity) when $h \to 0$ and the discrete replicator map $x_i' = x_if_i(x)/\bar f(x)$ when $h = 1$.

An interior state $\hat x$ (every $\hat x_i > 0$) is an **incentive stable state (ISS)** if, for all $x \ne \hat x$ in a neighbourhood of $\hat x$,

$$\sum_i\frac{\hat x_i\,\varphi_i(x)}{x_i} > \sum_i\varphi_i(x).$$

For the replicator incentive this is exactly the evolutionarily stable state (ESS) condition $\hat x\cdot f(x) > x\cdot f(x)$, where $u\cdot w = \sum_i u_iw_i$.

A **local Lyapunov function** at $\hat x$ is a function that is zero at $\hat x$, positive at every other point of a neighbourhood of $\hat x$, and has negative derivative along the dynamic at those points.

**Theorem.** For $\mathbb T = \mathbb R$, the Kullback–Leibler divergence $D(x) = \sum_i\hat x_i\log(\hat x_i/x_i)$ is a local Lyapunov function for the incentive dynamic if and only if $\hat x$ is an ISS. Hence an interior ISS is locally asymptotically stable in continuous time.

**Scope.** The source (arXiv:1210.5539v4) states Theorem 1 for $\mathbb T = h\mathbb Z$ with $0 \le h \le 1$, and Theorems 3–6 for the time-scale dynamics on $\mathbb T = h\mathbb Z$ ($0 < h \le 1$, Section 3.1) or $\mathbb R$; its Lemma 1 (Section 6) is an inequality, with equality stated only in the limit $h \to 0$. The theorem here is restricted to $\mathbb T = \mathbb R$, because the same claim in discrete time is false for every $\mathbb T = h\mathbb Z$ with $h > 0$. Counterexample: replicator incentive, $n = 2$, $f(x) = A'x$ with $A' = \begin{pmatrix}0&6\\6&0\end{pmatrix}$, $\hat x = (\tfrac12,\tfrac12)$, $h = 1$, and $p = x_1$. The ISS condition holds ($3(1-2p)^2 > 0$), but with $q = p - \tfrac12$ the map is $q' = -2q + 12q^3$, so $\hat x$ is unstable and $D$ grows from $0.000200$ to $0.000800$ in one step ($p = 0.51 \to 0.480012$). Scaling the payoff matrix by $k > 4/h$ breaks every $h \in (0,1]$.

## Sources

- Marc Harper, Dashiell E. A. Fryer, "Stability of Evolutionary Dynamics on Time Scales", arXiv (2012), arXiv:1210.5539. Section 2 (incentive dynamics and ISS); Section 3 (3.1, time scales; 3.2, the time-scale replicator; Theorem 1); Sections 6–8 (Lemma 1 and Theorems 3–6, cited in the scope note). <https://doi.org/10.48550/arXiv.1210.5539>. Published version: "Lyapunov Functions for Time-Scale Dynamics on Riemannian Geometries of the Simplex", Dynamic Games and Applications 5(3) (2015), 318–333, <https://doi.org/10.1007/s13235-014-0124-0>; locators above refer to the arXiv version.

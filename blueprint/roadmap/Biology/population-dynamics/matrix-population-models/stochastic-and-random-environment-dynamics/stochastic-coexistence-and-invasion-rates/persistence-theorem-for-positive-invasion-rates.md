# Persistence theorem for positive invasion rates

This page asks when a community of species in a random environment stays away from the set where some species is extinct. The densities are driven by i.i.d. environmental states and an auxiliary variable. The question is answered in terms of the invasion rates of the species at invariant measures on the extinction set.

Let $X(t) = (X_1(t), \dots, X_n(t)) \in \mathbb{R}_+^n$ be species densities and $Y(t) \in \mathbb{R}^{\kappa_0}$ an auxiliary
variable (feedbacks, forcing, structure), driven by i.i.d. environmental states $\xi(0), \xi(1), \dots$ in a Polish space $\Xi$:

$$X_i(t+1) = X_i(t)\, F_i(X(t), Y(t), \xi(t)), \quad i = 1, \dots, n, \qquad Y(t+1) = G(X(t), Y(t), \xi(t)).$$

Assume each fitness $F_i(z, \xi)$ is strictly positive, continuous in $z = (x,y)$ and jointly measurable, $G$ is continuous in $z$ and
measurable, and there is a Lyapunov function $V : S \to \mathbb{R}_+$ on $S = \mathbb{R}_+^n \times \mathbb{R}^{\kappa_0}$ with
$V(x,y) \ge |x|^{\gamma_1} + 1$, $V(z) \to \infty$ as $|z| \to \infty$, and
$E[V(x \circ F(z,\xi), G(z,\xi))\, h(z,\xi)] \le \rho V(z) + C$ for some $\rho \in (0,1)$, $C, \gamma_1, \gamma_3 > 0$, where
$h(z,\xi) = \bigl(\max_i \max\{F_i(z,\xi), F_i(z,\xi)^{-1}\}\bigr)^{\gamma_3}$ and $\circ$ is the Hadamard product, so $x \circ F(z,\xi)$ is the vector with entries $x_i F_i(z,\xi)$. Here $E$ is the expectation over an environmental state $\xi$ with the common law of the $\xi(t)$, and $|\cdot|$ is the Euclidean norm. Let
$S_0 = \{ \min_i x_i = 0 \}$ be the extinction set. For an ergodic invariant probability measure $\mu$ of $Z = (X, Y)$, its species
support is $S(\mu) = \{ i : \mu(x_i > 0) = 1 \}$ and the **invasion rate** of species $i$ is

$$r_i(\mu) = \int_S E[\log F_i(z, \xi(1))]\, \mu(dz).$$

It exists, is finite, and $r_i(\mu) = 0$ for every $i \in S(\mu)$. Let $\mathcal M$ be the set of ergodic invariant probability measures
supported on $S_0$, and let $\operatorname{Conv}(\mathcal M)$ be the set of convex combinations of measures in $\mathcal M$. Write $\Pr_z$ for probability when the process starts at $Z(0) = z$, and $\mathbf 1\{\cdot\}$ for the indicator of an event.

**Theorem.** If for every invariant measure $\mu \in \operatorname{Conv}(\mathcal M)$

$$\max_{1 \le i \le n} r_i(\mu) > 0,$$

then the community is *almost surely stochastically persistent*: for every $\varepsilon > 0$ there is $\eta > 0$ such that for every
initial state $z \notin S_0$,

$$\Pr_z\Bigl( \liminf_{t\to\infty} \frac1t \sum_{s=1}^t \mathbf 1\{\min_i X_i(s) > \eta\} > 1 - \varepsilon \Bigr) = 1,$$

and it is *stochastically persistent in probability*: $\liminf_{t\to\infty} \Pr_z(\min_i X_i(t) > \eta) > 1 - \varepsilon$.

## Expansion

Near the boundary, $\log X_i(t) = \log X_i(0) + \sum_{s<t} \log F_i(Z(s), \xi(s))$, so the long-run growth of a rare species is governed by
the average of $\log F_i$ along the boundary dynamics, i.e. by $r_i(\mu)$ for whatever invariant law $\mu$ the process approximates
while near $S_0$. If every boundary invariant measure, including mixtures of ergodic ones, has some species with positive invasion rate,
one constructs (by a minimax argument over $\operatorname{Conv}(\mathcal M)$) weights $p_i > 0$ with $\sum_i p_i r_i(\mu) > 0$ for all
$\mu \in \mathcal M$, and $-\sum_i p_i \log x_i$ acts as an average Lyapunov function repelling the process from $S_0$. The moment
condition with $h$ prevents violent crashes to low density in one step, which can otherwise break persistence. (Hening, Nguyen and
Chesson 2021, Equations 2.1–2.5, Assumption 2.1, Proposition 2.1 and Theorem 2.1; extends Benaïm and Schreiber 2019 to
non-compact state spaces.)

## Sources

- A. Hening, D. H. Nguyen, and P. Chesson, "A general theory of coexistence and extinction for stochastic ecological communities", Journal of Mathematical Biology 82 (2021), article 56, <https://doi.org/10.1007/s00285-021-01606-1>. Theorem 2.1.

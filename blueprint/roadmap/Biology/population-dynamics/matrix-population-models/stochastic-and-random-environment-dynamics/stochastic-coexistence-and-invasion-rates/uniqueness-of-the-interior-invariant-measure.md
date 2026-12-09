# Uniqueness of the interior invariant measure

This page asks when a persistent stochastic community has only one stationary law on the interior of its state space, where every species is present. It also asks how the long-run time averages of the process behave when it starts in that interior.

Let $X(t) = (X_1(t), \dots, X_n(t)) \in \mathbb{R}_+^n$ be species densities and $Y(t) \in \mathbb{R}^{\kappa_0}$ an auxiliary
variable (feedbacks, forcing, structure), driven by i.i.d. environmental states $\xi(0), \xi(1), \dots$ in a Polish space $\Xi$:

$$X_i(t+1) = X_i(t)\, F_i(X(t), Y(t), \xi(t)), \quad i = 1, \dots, n, \qquad Y(t+1) = G(X(t), Y(t), \xi(t)).$$

Assume each fitness $F_i(z, \xi)$ is strictly positive, continuous in $z = (x,y)$ and jointly measurable, $G$ is continuous in $z$ and
measurable, and there is a Lyapunov function $V : S \to \mathbb{R}_+$ on $S = \mathbb{R}_+^n \times \mathbb{R}^{\kappa_0}$ with
$V(x,y) \ge |x|^{\gamma_1} + 1$, $V(z) \to \infty$ as $|z| \to \infty$, and
$E[V(x \circ F(z,\xi), G(z,\xi))\, h(z,\xi)] \le \rho V(z) + C$ for some $\rho \in (0,1)$, $C, \gamma_1, \gamma_3 > 0$, where
$h(z,\xi) = \bigl(\max_i \max\{F_i(z,\xi), F_i(z,\xi)^{-1}\}\bigr)^{\gamma_3}$ and $\circ$ is the Hadamard product, so $x \circ F(z,\xi)$ is the vector with entries $x_i F_i(z,\xi)$. Here $E$ is the expectation over an environmental state $\xi$ with the common law of the $\xi(t)$, and $|\cdot|$ is the Euclidean norm. Let
$S_0 = \{ \min_i x_i = 0 \}$ be the extinction set, so $S \setminus S_0$ is the interior, where every species is present. For an ergodic invariant probability measure $\mu$ of $Z = (X, Y)$, the **invasion rate** of species $i$ is

$$r_i(\mu) = \int_S E[\log F_i(z, \xi(1))]\, \mu(dz).$$

Let $\mathcal M$ be the set of ergodic invariant probability measures
supported on $S_0$, and let $\operatorname{Conv}(\mathcal M)$ be the set of convex combinations of measures in $\mathcal M$. Write $P^k(z, \cdot)$ for the $k$-step transition kernel of $Z$, and call
$\tilde z$ *accessible* from $z$ if $P^k(z, U) > 0$ for some $k \ge 0$ for every neighbourhood $U$ of $\tilde z$. Write $\delta_{z}$ for the unit point mass at $z$, so $t^{-1}\sum_{s=1}^t \delta_{Z(s)}$ is the random occupation measure of the process up to time $t$.

**Theorem.** Suppose that $\max_{1 \le i \le n} r_i(\mu) > 0$ for every invariant measure $\mu \in \operatorname{Conv}(\mathcal M)$, and suppose in addition that there are a point $z^* \in S \setminus S_0$ accessible from every $z \in S \setminus S_0$,
a neighbourhood $U$ of $z^*$, a nonzero measure $\iota$ on $S \setminus S_0$ and a probability measure $\gamma$ on $\{1, 2, \dots\}$ such that
$\sum_{k \ge 1} \gamma(k) P^k(z, \cdot) \ge \iota(\cdot)$ for every $z \in U$. Then there is a unique invariant probability measure $\pi$ on $S \setminus S_0$, and for every $z \in S \setminus S_0$ the random occupation measures $t^{-1}\sum_{s=1}^t \delta_{Z(s)}$ converge weakly to $\pi$
almost surely.

Both requirements matter: a minorization near a point of one closed class of the interior says nothing about another class
that cannot reach it, so without accessibility of $z^*$ from every interior state the interior may carry several invariant laws.

## Sources

- A. Hening, D. H. Nguyen, and P. Chesson, "A general theory of coexistence and extinction for stochastic ecological communities", Journal of Mathematical Biology 82 (2021), article 56, <https://doi.org/10.1007/s00285-021-01606-1>. Theorem 2.2.

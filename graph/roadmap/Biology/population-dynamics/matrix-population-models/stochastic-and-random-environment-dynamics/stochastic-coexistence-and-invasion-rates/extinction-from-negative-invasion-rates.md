# Extinction from negative weighted invasion rates

Let $X(t) = (X_1(t), \dots, X_n(t)) \in \mathbb{R}_+^n$ be the densities of $n \ge 1$ species and $Y(t) \in \mathbb{R}^{\kappa_0}$ an auxiliary
variable (feedbacks, forcing, structure), driven by i.i.d. environmental states $\xi(0), \xi(1), \dots$ in a Polish space $\Xi$:

$$X_i(t+1) = X_i(t)\, F_i(X(t), Y(t), \xi(t)), \quad i = 1, \dots, n, \qquad Y(t+1) = G(X(t), Y(t), \xi(t)).$$

Assume each fitness $F_i(z, \xi)$ is strictly positive, continuous in $z = (x,y)$ and jointly measurable, $G$ is continuous in $z$ and
measurable, and there is a measurable Lyapunov function $V : S \to \mathbb{R}_+$ on $S = \mathbb{R}_+^n \times \mathbb{R}^{\kappa_0}$ with
$V(x,y) \ge |x|^{\gamma_1} + 1$, $V(z) \to \infty$ as $|z| \to \infty$, and
$E[V(x \circ F(z,\xi), G(z,\xi))\, h(z,\xi)] \le \rho V(z) + C$ for some $\rho \in (0,1)$, $C, \gamma_1, \gamma_3 > 0$, where
$h(z,\xi) = \bigl(\max_i \max\{F_i(z,\xi), F_i(z,\xi)^{-1}\}\bigr)^{\gamma_3}$ and $\circ$ is the Hadamard product. Let
$S_0 = \{ \min_i x_i = 0 \}$ be the extinction set. For an ergodic invariant probability measure $\mu$ of $Z = (X, Y)$, the **invasion rate** of species $i$ is

$$r_i(\mu) = \int_S E[\log F_i(z, \xi(1))]\, \mu(dz).$$

The theorem assumes that $z \mapsto E[\log F_i(z, \xi(1))]$ is $\mu$-integrable for every such $\mu$ and every $i$, and that every expectation written on this page is finite. Let $\mathcal M$ be the set of ergodic invariant probability measures
supported on $S_0$.

Write $P V(z) = E_z V(Z(1))$, and call $\tilde z$ *accessible* from $z$ if for every neighbourhood $U$ of $\tilde z$ some $k \ge 0$ has
$\Pr_z(Z(k) \in U) > 0$. Assume in addition (Assumption 2.2 of the source) that there are $\phi : S \to (0,\infty)$ and constants
$C, \delta_\phi > 0$ such that for all $z \in S$

$$E_z V(Z(1)) \le V(z) - \phi(z) + C$$

and

$$E_z\bigl(V(Z(1)) - P V(z)\bigr)^2 + E\,\bigl|\log F(z, \xi(1)) - E \log F(z, \xi(1))\bigr|^2 \le \delta_\phi\, \phi(z),$$

where $\log F = (\log F_1, \dots, \log F_n)$ and $|\cdot|$ is the Euclidean norm. Assume also that $S_0$ is *accessible*: from every
$z \in S \setminus S_0$ some point of $S_0$ is accessible.

**Theorem (extinction).** If there are $p_1, \dots, p_n > 0$ such that

$$\sum_{i=1}^n p_i\, r_i(\mu) < 0 \quad \text{for every } \mu \in \mathcal M,$$

then there is a constant $\alpha > 0$, not depending on the initial state, such that for every $z \in S$ (with $\log 0 = -\infty$)

$$\Pr_z\Bigl( \limsup_{t\to\infty} \frac{\log \min_i X_i(t)}{t} \le -\alpha \Bigr) = 1,$$

## Sources

- A. Hening, D. H. Nguyen, and P. Chesson, "A general theory of coexistence and extinction for stochastic ecological communities", Journal of Mathematical Biology 82 (2021), article 56, <https://doi.org/10.1007/s00285-021-01606-1>.

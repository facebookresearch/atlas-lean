# Mean-field sparse optimal control problem for leaders and followers

Fornasier–Piccoli–Rossi control a population through $m$ leaders only: the leaders follow controlled ODEs, the followers form a measure $\mu_t$ that solves an uncontrolled Vlasov-type equation, and the cost adds a running cost $L$ to the $\ell^1$ norm of the leaders' controls; they prove this coupled ODE–PDE system is well posed for each control.

Let $d, m \ge 1$, $T > 0$, and let $U$ be a fixed nonempty compact subset of $\mathbb{R}^{d \times m}$ with $U \subset B(0, U)$ for some $U > 0$; admissible controls are $u = (u_1, \dots, u_m) \in L^1([0, T], U)$. Assume

- **(H)** $H : \mathbb{R}^{2d} \to \mathbb{R}^d$ is locally Lipschitz and $|H(\xi)| \le C(1 + |\xi|)$ for some $C > 0$ and all $\xi \in \mathbb{R}^{2d}$.

$H$ acts by convolution, $(H \ast \mu)(\xi) = \int_{\mathbb{R}^{2d}} H(\xi - \zeta)\, d\mu(\zeta)$. Let $\mathcal{X} = \mathbb{R}^{2d \times m} \times \mathcal{P}_1(\mathbb{R}^{2d})$ with

$$
\|(y, w, \mu) - (y', w', \mu')\|_{\mathcal{X}} = \frac{1}{m} \sum_{k=1}^m \bigl(|y_k - y_k'| + |w_k - w_k'|\bigr) + W_1(\mu, \mu'), \tag{3.5}
$$

and, for leader states $(y_k(t), w_k(t))$, let $\mu_m(t) = \frac{1}{m} \sum_{k=1}^m \delta_{(y_k(t), w_k(t))}$.

**Finite system.** With $N$ followers $(x_i, v_i)$ and $\mu_N(t) = \frac{1}{N} \sum_{i=1}^N \delta_{(x_i(t), v_i(t))}$, the controlled leader–follower system (Section 1) is

$$
\dot{y}_k = w_k, \quad \dot{w}_k = H \ast \mu_m(y_k, w_k) + H \ast \mu_N(y_k, w_k) + u_k \ (k \le m), \qquad \dot{x}_i = v_i, \quad \dot{v}_i = H \ast \mu_m(x_i, v_i) + H \ast \mu_N(x_i, v_i) \ (i \le N), \tag{1.9}
$$

solved in the Carathéodory sense.

**Definition 3.1 (solution of the leader–follower system).** Given $u \in L^1([0, T], U)$, a map $(y, w, \mu) : [0, T] \to \mathcal{X}$ is a solution of

$$
\dot{y}_k = w_k, \qquad \dot{w}_k = H \ast (\mu + \mu_m)(y_k, w_k) + u_k \quad (k = 1, \dots, m), \qquad \partial_t \mu + v \cdot \nabla_x \mu = \nabla_v \cdot \bigl[(H \ast (\mu + \mu_m))\, \mu\bigr] \tag{3.4}
$$

with control $u$ if: $\operatorname{supp}(\mu(t)) \subset B(0, R)$ for all $t \in [0, T]$ and some $R > 0$; the map is continuous in time for the metric (3.5); $(y, w)$ is a Carathéodory solution of the leader equations with the field $H \ast (\mu + \mu_m)$; and $\frac{d}{dt} \int \varphi\, d\mu(t) = \int \nabla \varphi \cdot \omega_{H, \mu, y, w}(t, x, v)\, d\mu(t)(x, v)$ in the sense of distributions for every $\varphi \in C_c^\infty(\mathbb{R}^d \times \mathbb{R}^d)$, with $\omega_{H, \mu, y, w}(t, x, v) = \bigl(v,\, H \ast \mu(t)(x, v) + H \ast \mu_m(t)(x, v)\bigr)$. It has initial data $(y^0, w^0, \mu^0) \in \mathcal{X}$, $\mu^0$ of bounded support, if moreover $(y(0), w(0), \mu(0)) = (y^0, w^0, \mu^0)$.

**Well-posedness (Proposition 3.2 and Theorem 3.3).** For a fixed control $u$ and two solutions of (3.4) with compactly supported initial data there is $C_T > 0$ with $\|(y^1, w^1, \mu^1)(t) - (y^2, w^2, \mu^2)(t)\|_{\mathcal{X}} \le C_T \|(y^{0,1}, w^{0,1}, \mu^{0,1}) - (y^{0,2}, w^{0,2}, \mu^{0,2})\|_{\mathcal{X}}$ for all $t \in [0, T]$. If $\operatorname{supp}(\mu^0) \subset B(0, R)$, the atomic measures $\mu_N^0 = \frac{1}{N} \sum_{i=1}^N \delta_{(x_{i,N}^0, v_{i,N}^0)}$ are supported in $B(0, R)$ with $W_1(\mu_N^0, \mu^0) \to 0$, and $u_N \rightharpoonup u^*$ weakly in $L^1([0, T], U)$, then the solutions of the finite system (1.9) with $N$ followers, controls $u_N$, leader initial data $(y^0, w^0)$ and follower initial data $(x_{i,N}^0, v_{i,N}^0)$ converge in $C^0([0, T], \mathcal{X})$ to a solution of (3.4) with initial data $(y^0, w^0, \mu^0)$ and control $u^*$.

**The problem.** Assume

- **(L)** $L : \mathcal{X} \to \mathbb{R}_+$ is continuous for the distance induced by $\|\cdot\|_{\mathcal{X}}$.

Given $(y^0, w^0, \mu^0) \in \mathcal{X}$ with $\operatorname{supp}(\mu^0) \subset B(0, R)$, the **mean-field sparse optimal control problem** is

$$
\min_{u \in L^1([0, T], U)} \int_0^T \Bigl( L\bigl(y(t), w(t), \mu(t)\bigr) + \frac{1}{m} \sum_{k=1}^m |u_k(t)| \Bigr)\, dt, \tag{5.8}
$$

where $(y, w, \mu)$ is the unique solution of (3.4) with initial data $(y^0, w^0, \mu^0)$ and control $u$ in the sense of Definition 3.1.

## Remarks

The source's claims beyond the statement above. On the alternative of feedback controls acting on the whole population, the introduction (Section 1) says: "This approach has been recently explored in [22], where a proof of a simultaneous Γ-limit and mean-field limit of the finite dimensional optimal controls for (1.6) to a corresponding infinite dimensional optimal control for (1.5) has been established."

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the distance $W_1$ in (3.5).

## Proof depends on

- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md): the stability estimate of Proposition 3.2.

## Sources

- [M. Fornasier, B. Piccoli, and F. Rossi, Mean-field sparse optimal control, *Philos. Trans. R. Soc. A* 372 (2014), 20130400](https://doi.org/10.1098/rsta.2013.0400), Section 1, system (1.9); Section 2, hypothesis (H); Section 3, Definition 3.1, Proposition 3.2 and Theorem 3.3; Section 4, hypothesis (L); Section 5, problem (5.8).

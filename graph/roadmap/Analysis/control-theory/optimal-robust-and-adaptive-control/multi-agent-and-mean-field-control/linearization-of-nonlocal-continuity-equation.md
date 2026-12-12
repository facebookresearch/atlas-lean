# Linearization of non-local continuity equations under initial and additive perturbations

Bonnet–Frankowska show that perturbing the initial measure of a non-local continuity equation by $(\mathrm{Id} + \varepsilon F^0)_\#$ and its velocity by $\varepsilon w$ moves the solution by push-forward maps $\mathrm{Id} + \varepsilon F + o(\varepsilon)$, where $F$ solves an explicit linearized non-local Cauchy problem.

Let $d \ge 1$, $T > 0$, $p \in [1, +\infty)$; for a compact $K \subset \mathbb{R}^d$, $\mathcal{P}(K)$ is viewed in $(\mathcal{P}_p(\mathbb{R}^d), W_p)$, and $M_1(\mu) = \int |x|\, d\mu(x)$. Gradients in the measure variable are those of the page [Localized Wasserstein subdifferentials and the Hamiltonian of mean-field control](wasserstein-subdifferential-and-symplectic-hamiltonian-flow.md) (Definitions 3.3 and 3.8). A non-local velocity field $v : [0, T] \times \mathcal{P}_c(\mathbb{R}^d) \times \mathbb{R}^d \to \mathbb{R}^d$ satisfies:

- **(CE)** for every $R > 0$, with $K := B(0, R)$: $t \mapsto v(t, \mu, x)$ is $\mathcal{L}^1$-measurable, $|v(t, \mu, x)| \le m(t)(1 + |x| + M_1(\mu))$ for some $m(\cdot) \in L^1([0, T], \mathbb{R}_+)$, and there are $l_K(\cdot), L_K(\cdot) \in L^1([0, T], \mathbb{R}_+)$ with $|v(t, \mu, x) - v(t, \mu, y)| \le l_K(t)|x - y|$ and $|v(t, \mu, x) - v(t, \nu, x)| \le L_K(t)\, W_p(\mu, \nu)$ for almost every $t$, all $\mu, \nu \in \mathcal{P}(K)$ and all $x, y \in K$;
- **(H)** for every $R > 0$, with $K := B(0, R)$: $v$ satisfies (CE); for almost every $t$ and every $\mu$, $x \mapsto v(t, \mu, x)$ is Fréchet differentiable and $(\mu, x) \in \mathcal{P}(K) \times K \mapsto D_x v(t, \mu, x)$ is continuous; for almost every $t$ and every $x$, $\mu \mapsto v(t, \mu, x)$ is locally differentiable and $(\mu, x, y) \in \mathcal{P}(K) \times K \times K \mapsto D_\mu v(t, \mu, x)(y)$ is continuous.

A Carathéodory field $w : [0, T] \times \mathbb{R}^d \to \mathbb{R}^d$ independent of $\mu$ satisfies (CE) if it is sublinear and locally Lipschitz in space with constants $m(\cdot), l_K(\cdot) \in L^1([0, T], \mathbb{R}_+)$ (Remark 2.10). Under (CE), the Cauchy problem $\partial_t \mu(t) + \operatorname{div}(v(t, \mu(t)) \mu(t)) = 0$, $\mu(0) = \mu^0 \in \mathcal{P}_c(\mathbb{R}^d)$, (35), has a unique solution, $\mu(t) = \Phi_{(0,t)}[\mu^0]\,(\cdot)_\# \mu^0$, with the non-local flows $\Phi_{(s,t)}[\mu(s)]\,(x) = x + \int_s^t v\bigl(\sigma, \mu(\sigma), \Phi_{(s,\sigma)}[\mu(s)]\,(x)\bigr)\, d\sigma$ (Remark 2.9, Corollary 2.12, (11)–(12)).

**Proposition (Bonnet–Frankowska, Proposition 3.10).** Let $\mu^0 \in \mathcal{P}(B(0, r))$ for some $r > 0$, let $v$ satisfy (H), and let $\mu(\cdot) \in \mathrm{AC}([0, T], \mathcal{P}(K))$ be the solution of (35), where $K := B(0, R_r)$ is the ball given by (10). Let $F^0 \in C^0(\mathbb{R}^d, \mathbb{R}^d)$, let $w$ be a Carathéodory field satisfying (CE), and for $\varepsilon \in [-1, 1]$ let $\mu_\varepsilon(\cdot)$ solve

$$
\partial_t \mu_\varepsilon(t) + \operatorname{div}\Bigl(\bigl(v(t, \mu_\varepsilon(t)) + \varepsilon w(t)\bigr)\mu_\varepsilon(t)\Bigr) = 0, \qquad \mu_\varepsilon(0) = (\mathrm{Id} + \varepsilon F^0)_\# \mu^0. \tag{36}
$$

Then there are maps $(G_\varepsilon(\cdot, \cdot)) \subset C^0([0, T] \times K, \mathbb{R}^d)$ with $\mu_\varepsilon(t) = G_\varepsilon(t, \cdot)_\# \mu(t)$ for all $t \in [0, T]$ and $\varepsilon \in [-1, 1]$, and

$$
G_\varepsilon(t, \cdot) = \mathrm{Id} + \varepsilon F\bigl(t, \Phi_{(t,0)}[\mu(t)]\,(\cdot)\bigr) + o_t(\varepsilon), \qquad \sup_{t \in [0, T]} \|o_t(\varepsilon)\|_{C^0(K, \mathbb{R}^d)} = o(\varepsilon), \tag{38}
$$

where $F \in C^0([0, T] \times K, \mathbb{R}^d)$ is the unique solution of the linearized non-local Cauchy problem, with $\Phi = \Phi_{(0,t)}[\mu^0]$,

$$
\partial_t F(t, x) = D_x v\bigl(t, \mu(t), \Phi(x)\bigr) F(t, x) + w\bigl(t, \Phi(x)\bigr) + \int_{\mathbb{R}^d} D_\mu v\bigl(t, \mu(t), \Phi(x)\bigr)\bigl(\Phi(y)\bigr) F(t, y)\, d\mu^0(y), \qquad F(0, x) = F^0(x). \tag{39}
$$

## Remarks

The source's claims beyond the statement above. Before Proposition 3.10 (Section 3.2): "Similar techniques were applied in [10, 12] in the particular case of perturbations induced by needle variations (see e.g. [47])." Bonnet–Rossi, in Section 3.1, "The Pontryagin Maximum Principle with no interaction field and no running cost", state for the needle variation (32) (Lemma 1): "There exists a family of functions $G_T^{\omega,\tau}(\cdot,\cdot) \in \mathrm{Lip}((-\bar{\epsilon}, \bar{\epsilon}), C^0(\mathbb{R}^d, \mathbb{R}^d))$ such that they are $C^1$-diffeomorphisms over $B(0, R_T)$ for all $\epsilon \ge 0$ and it holds $\tilde{\mu}_T(\epsilon) = G_T^{\omega,\tau}(\epsilon, \cdot)_\# \mu^*(T)$."

## Depends on

- [Localized Wasserstein subdifferentials and the Hamiltonian of mean-field control](wasserstein-subdifferential-and-symplectic-hamiltonian-flow.md): local differentiability and the gradients $D_\mu v$.

## Proof depends on

- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md): the a priori estimates on the perturbed flows.

## Sources

- [B. Bonnet and H. Frankowska, Necessary optimality conditions for optimal control problems in Wasserstein spaces, *Appl. Math. Optim.* 84 (2021), 1281–1330](https://doi.org/10.1007/s00245-021-09772-w), Section 2, hypotheses (CE), Remark 2.10, Theorem 2.11 with (10), Corollary 2.12 with (11)–(12); Section 3.2, hypotheses (H) and Proposition 3.10.
- [B. Bonnet and F. Rossi, The Pontryagin maximum principle in the Wasserstein space, *Calc. Var. Partial Differential Equations* 58 (2019), Article 15](https://doi.org/10.1007/s00526-018-1447-2), Section 3.1, equation (32) and Lemma 1.

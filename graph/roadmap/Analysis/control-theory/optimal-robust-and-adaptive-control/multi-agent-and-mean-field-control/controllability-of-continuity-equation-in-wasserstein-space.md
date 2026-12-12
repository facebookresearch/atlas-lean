# Approximate and exact controllability of the continuity equation with a localized control

Duprez–Morancey–Rossi steer a measure transported by a fixed Lipschitz field $v$ with a control acting only on an open set $\omega$: if $v$ carries the initial support into $\omega$ and the target support comes from $\omega$, compactly supported absolutely continuous measures can be steered approximately with Lipschitz controls, and any compactly supported measures exactly with Borel controls.

Let $d \ge 1$, let $v : \mathbb{R}^d \to \mathbb{R}^d$ be Lipschitz and uniformly bounded, let $\omega \subset \mathbb{R}^d$ be a nonempty open connected set, and consider

$$
\partial_t \mu + \nabla \cdot \bigl((v + \mathbf{1}_\omega u)\mu\bigr) = 0 \quad \text{in } \mathbb{R}^d \times \mathbb{R}_+, \qquad \mu(0) = \mu_0 \quad \text{in } \mathbb{R}^d, \tag{1}
$$

with admissible controls $\mathbf{1}_\omega u : \mathbb{R}^d \times \mathbb{R}_+ \to \mathbb{R}^d$. $\mathcal{P}_c(\mathbb{R}^d)$ is the set of compactly supported probability measures, $W_p$ the Wasserstein distance of order $p \in [1, \infty)$, and $\Phi_t^v$ the flow of $\dot{x} = v(x)$. Solutions are the weak solutions of Definition 3: pairs $(\mu, w)$, here with $w = v + \mathbf{1}_\omega u$, such that $\int_0^T \int_{\mathbb{R}^d} |w(t)|\, d\mu(t)\, dt < \infty$, for every continuous bounded $\xi$ $t \mapsto \int \xi\, d\mu(t)$ is absolutely continuous and $\frac{d}{dt} \int \psi\, d\mu(t) = \int \langle \nabla \psi, v + \mathbf{1}_\omega u \rangle\, d\mu(t)$ for almost every $t$ and all $\psi \in C_c^\infty(\mathbb{R}^d)$. System (1) is **approximately controllable** from $\mu_0$ to $\mu_1$ on $[0, T]$ if for each $\varepsilon > 0$ some control $\mathbf{1}_\omega u$ gives a solution with $W_p(\mu_1, \mu(T)) \le \varepsilon$, and **exactly controllable** if some control gives $\mu(T) = \mu_1$ (Definition 5).

**Condition 1.1 (geometrical condition).** (i) For each $x_0 \in \operatorname{supp}(\mu_0)$ there is $t_0 > 0$ with $\Phi_{t_0}^v(x_0) \in \omega$; (ii) for each $x_1 \in \operatorname{supp}(\mu_1)$ there is $t_1 > 0$ with $\Phi_{-t_1}^v(x_1) \in \omega$.

**Theorem (Duprez–Morancey–Rossi, Theorems 1.1 and 1.2).** Let $\mu_0, \mu_1$ be compactly supported probability measures on $\mathbb{R}^d$ satisfying Condition 1.1.

1. (**Lipschitz controls; Theorem 1.1.**) If $\mu_0$ and $\mu_1$ are absolutely continuous with respect to the Lebesgue measure, there exists $T$ such that System (1) is approximately controllable on $[0, T]$ from $\mu_0$ to $\mu_1$ with a control $\mathbf{1}_\omega u$ uniformly bounded, Lipschitz in space and measurable in time.
2. (**Borel controls; Theorem 1.2.**) There exist $T > 0$, a Borel vector field $\mathbf{1}_\omega u : \mathbb{R}^d \times \mathbb{R}_+ \to \mathbb{R}^d$ and a weak solution $\mu$ of (1) (Definition 3) with $\mu(T) = \mu_1$.
3. (**No exact controllability with Lipschitz controls; Section 4.1.**) For a control $\mathbf{1}_\omega u$ that is uniformly bounded, Lipschitz in space and measurable in time, the flow of $v + \mathbf{1}_\omega u$ is a homeomorphism, so $\operatorname{supp}(\mu_0)$ and $\operatorname{supp}(\mu(T))$ are homeomorphic; hence if $\operatorname{supp}(\mu_0)$ and $\operatorname{supp}(\mu_1)$ are not homeomorphic, exact controllability does not hold with such controls. In particular a measure with connected support cannot be steered with Lipschitz controls to a measure whose support has two connected components, nor conversely.

## Remarks

The source's claims beyond the statement above. Definition 5 is followed by: "It is interesting to remark that, by using properties (6) of the Wasserstein distance, estimate (9) can be replaced by: $W_1(\mu_1, \mu(T)) \le \varepsilon$. Thus, in this work, we study approximate controllability by considering the distance $W_1$ only." On Borel controls the introduction adds: "The main drawback is that, in this less regular setting, System (1) is necessarily not well-posed. In particular, one has not necessarily uniqueness of the solution."

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the distance $W_p$ in Definition 5.

## Proof depends on

- [Global existence and uniqueness for globally Lipschitz ODEs](../../../ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md): the flows $\Phi_t^v$ and $\Phi_t^{v + \mathbf{1}_\omega u}$ of bounded Lipschitz fields.

## Sources

- [M. Duprez, M. Morancey, and F. Rossi, Approximate and exact controllability of the continuity equation with a localized vector field, *SIAM J. Control Optim.* 57 (2019), 1284–1311](https://doi.org/10.1137/17M1152917), Section 1, System (1), Condition 1.1, Theorems 1.1 and 1.2; Section 2, Definitions 3 and 5; Section 4.1.

# Well-posedness of nonlocal volume-constrained boundary-value problems

Under the nonlocal Poincaré–Friedrichs inequality, the nonlocal Dirichlet volume-constrained diffusion problem $-\mathcal{L}_\delta u = f$ in $\Omega$ with $u = g$ on $\Omega_{\mathcal{I}}$ admits a unique weak solution in $V_\delta(\Omega \cup \Omega_{\mathcal{I}})$ that depends continuously on the data and minimizes the nonlocal Dirichlet energy.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open domain, let $\delta > 0$, let $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$, and suppose the symmetric nonnegative kernel $\gamma_\delta$ satisfies the nonlocal Poincaré–Friedrichs inequality $\|v\|_{L^2(\Omega)} \le C_\delta |v|_{V_\delta(\widehat{\Omega})}$ on $V_{\delta, c}(\widehat{\Omega})$ (with Dirichlet collar $\Omega_{\mathcal{I}_d} = \Omega_{\mathcal{I}}$).

**(1) Dirichlet volume-constrained problem.** For every $f \in V_{\delta, c}(\widehat{\Omega})^*$ (in particular, every $f \in L^2(\Omega)$) and every trace datum $g$ admitting an extension $\tilde{g} \in V_\delta(\widehat{\Omega})$ with $\tilde{g}|_{\Omega_{\mathcal{I}}} = g$, there exists a unique weak solution $u \in \tilde{g} + V_{\delta, c}(\widehat{\Omega})$ satisfying

$$
B_\delta(u, v) = \langle f, v \rangle \qquad \text{for all } v \in V_{\delta, c}(\widehat{\Omega}).
$$

Moreover, with dual norm $\|f\|_{V_{\delta, c}^*}$ taken relative to the energy seminorm $|\cdot|_{V_\delta(\widehat{\Omega})}$, $u$ satisfies the stability estimate

$$
|u - \tilde{g}|_{V_\delta(\widehat{\Omega})} \le \|f\|_{V_{\delta, c}^*} + |\tilde{g}|_{V_\delta(\widehat{\Omega})}
$$

and is the unique minimizer over $w \in \tilde{g} + V_{\delta, c}(\widehat{\Omega})$ of the nonlocal Dirichlet energy

$$
J_\delta(w) = \frac{1}{2} B_\delta(w, w) - \langle f, w - \tilde{g} \rangle.
$$

**(2) Neumann volume-constrained problem.** When the nonlocal interaction flux $\mathcal{N}(\boldsymbol{\Theta}\mathcal{D}^* u) = g_{\mathcal{N}}$ is prescribed on all of $\Omega_{\mathcal{I}}$ (so $\Omega_{\mathcal{I}_d} = \emptyset$), suppose the nonlocal Poincaré–Wirtinger inequality holds on the zero-mean subspace $\mathring{V}_\delta(\widehat{\Omega})$ of functions in $V_\delta(\widehat{\Omega})$ with $\int_{\widehat{\Omega}} v\,dx = 0$, and suppose $f \in L^2(\Omega)$ and $g_{\mathcal{N}} \in L^2(\Omega_{\mathcal{I}})$ satisfy the flux-balance compatibility condition

$$
\int_\Omega f(x)\,dx = \int_{\Omega_{\mathcal{I}}} g_{\mathcal{N}}(x)\,dx.
$$

Then by the nonlocal first Green's identity, there exists a unique weak solution $u \in \mathring{V}_\delta(\widehat{\Omega})$ satisfying

$$
B_\delta(u, v) = \int_\Omega f(x) v(x)\,dx - \int_{\Omega_{\mathcal{I}}} g_{\mathcal{N}}(x) v(x)\,dx \qquad \text{for all } v \in \mathring{V}_\delta(\widehat{\Omega}).
$$

## Depends on

- [Nonlocal diffusion operator and energy bilinear form](nonlocal-diffusion-operator-and-bilinear-form.md)
- [Nonlocal Poincaré–Friedrichs inequality](nonlocal-and-fractional-sobolev-spaces/nonlocal-poincare-friedrichs-inequality.md)
- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../exists-unique-weak-solution.md)

## Proof depends on

- [Nonlocal diffusion operator and energy bilinear form](nonlocal-diffusion-operator-and-bilinear-form.md)
- [Nonlocal Gauss divergence and Green identities](nonlocal-gauss-and-green-identities.md)
- [Nonlocal Poincaré–Friedrichs inequality](nonlocal-and-fractional-sobolev-spaces/nonlocal-poincare-friedrichs-inequality.md)
- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../exists-unique-weak-solution.md)
- [Dirichlet's principle](../is-min-on-energy-iff.md)
- [Coercive bounded operators on a real Hilbert space are surjective](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/stampacchia-s-theorem/exists-eq-of-coercive.md)

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *Analysis and Approximation of Nonlocal Diffusion Problems with Volume Constraints*, SIAM Review 54(4) (2012), 667–696](https://doi.org/10.1137/110833294), Section 4, Theorem 4.1 and Section 4.4.
- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *A Nonlocal Vector Calculus, Nonlocal Volume-Constrained Problems, and Nonlocal Balance Laws*, Math. Models Methods Appl. Sci. 23(3) (2013), 493–540](https://doi.org/10.1142/s0218202512500546), Section 4, Theorems 4.1 and 4.2.

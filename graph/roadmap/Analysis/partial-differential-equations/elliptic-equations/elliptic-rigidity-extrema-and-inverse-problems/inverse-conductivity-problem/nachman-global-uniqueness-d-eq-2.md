# Nachman's global uniqueness and reconstruction in $d = 2$

On a bounded planar Lipschitz domain $\Omega \subset \mathbb{R}^2$, the Dirichlet-to-Neumann map uniquely determines any strictly positive conductivity $\gamma \in W^{2,p}(\Omega)$ ($p > 1$), with constructive recovery $\gamma^{1/2}(z) = \lim_{k \to 0} \mu(z, k)$ via the $\bar\partial$-method.

**Theorem (Nachman, 1996).** Let $\Omega \subset \mathbb{R}^2$ be a nonempty bounded connected open domain with [Lipschitz boundary](../regularity-of-domain-boundaries/has-lipschitz-boundary.md), and let $p > 1$. Let $\gamma_1, \gamma_2 \in W^{2, p}(\Omega)$ be real-valued conductivities bounded below by a positive constant $\gamma_{\min} > 0$. If $\Lambda_{\gamma_1} = \Lambda_{\gamma_2}$, then $\gamma_1 = \gamma_2$ in $\Omega$. Furthermore, extending $\gamma$ to $W^{2, p}(\mathbb{R}^2)$ with $\gamma \equiv 1$ outside a bounded smooth domain, the planar CGO solution $\psi(\cdot, k) = e^{i k z} \mu(\cdot, k)$ exists uniquely for every $k \in \mathbb{C} \setminus \{0\}$ (no exceptional points), $\Lambda_\gamma$ determines $\psi(\cdot, k)|_{\partial\Omega}$ and $\mathbf{t}(k)$ for every $k \ne 0$, $\mu$ satisfies the $\bar\partial_k$-equation

$$
\frac{\partial \mu}{\partial \bar{k}}(z, k) = \frac{1}{4\pi \bar{k}}\, \mathbf{t}(k)\, e^{-i(k z + \bar{k}\bar{z})}\, \overline{\mu(z, k)} \qquad (k \in \mathbb{C} \setminus \{0\}),
$$

and solving it recovers $\gamma^{1/2}(z) = \lim_{k \to 0} \mu(z, k)$.

## Expansion

- Boundary determination and Liouville reduction for $W^{2,p}$ conductivities on Lipschitz domains, and determination of the Dirichlet-to-Neumann map on a smooth enclosing domain for a fixed exterior extension.
- Direct scattering for $q = \gamma^{-1/2} \Delta(\gamma^{1/2})$ at every $k \ne 0$: absence of exceptional points, unique solvability of the Faddeev single-layer equation for the CGO trace, and the Alessandrini-type boundary formula for $\mathbf{t}(k)$.
- The Beals–Coifman–Nachman $\bar\partial_k$-equation for $\mu$, existence and uniqueness of the normalized solution of its integral equation on $\mathbb{C}$, and the low-frequency limit $\lim_{k \to 0} \mu(z, k) = \gamma^{1/2}(z)$.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Nachman's planar CGO solutions and $\bar\partial$ scattering transform](planar-dbar-scattering-transform.md)
- [Planar domains with Lipschitz boundary](../regularity-of-domain-boundaries/has-lipschitz-boundary.md)
- [The Sobolev class $W^{2,p}(\Omega)$](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The whole-plane Sobolev space $W^{2,p}(\mathbb{R}^2)$](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [$C^k$ and $C^{k,\alpha}$ boundary regularity of open sets in $\mathbb{R}^n$](../../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [The Wirtinger derivative $\partial/\partial\bar{k}$](../../../../complex-analysis/several-complex-variables/hartogs-extension-theorem/bar-deriv.md)

## Proof depends on

- [Nachman's planar CGO solutions and $\bar\partial$ scattering transform](planar-dbar-scattering-transform.md)
- [Liouville reduction from conductivity to the Schrödinger equation](liouville-reduction-to-schrodinger.md)
- [Boundary determination of conductivity and normal derivatives](boundary-determination-of-conductivity.md)
- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md)
- [Stein's bounded Sobolev extension operator on Lipschitz domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/stein-universal-sobolev-extension.md)
- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)
- [The conjugated Laplacian and Faddeev multiplier at $\zeta = (ik,-k)$](weighted-l2-spaces-and-faddeev-operator.md)
- [The Fredholm alternative for compact operators on Banach spaces](../../../../operator-theory/compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [The Cauchy–Green transform on the spectral plane](../../../../complex-analysis/cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/cauchy-green-transform.md)

## Sources

- A. I. Nachman, [*Global uniqueness for a two-dimensional inverse boundary value problem*](https://doi.org/10.2307/2118653), Ann. of Math. 143(1) (1996), 71–96: Theorem 1 and Sections 2–6.

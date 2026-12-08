# Nachman's global uniqueness and reconstruction in $d = 2$

On a bounded planar Lipschitz domain $\Omega \subset \mathbb{R}^2$, the Dirichlet-to-Neumann map uniquely determines any strictly positive conductivity $\gamma \in W^{2,p}(\Omega)$ ($p > 1$), with constructive recovery $\gamma^{1/2}(z) = \lim_{k \to 0} \mu(z, k)$ via the $\bar\partial$-method.

**Theorem (Nachman, 1996).** Let $\Omega \subset \mathbb{R}^2$ be a nonempty bounded connected open domain with [Lipschitz boundary](../regularity-of-domain-boundaries/has-lipschitz-boundary.md), and let $p > 1$. Let $\gamma_1, \gamma_2 \in W^{2, p}(\Omega)$ be real-valued conductivities bounded below by a positive constant $\gamma_{\min} > 0$. If $\Lambda_{\gamma_1} = \Lambda_{\gamma_2}$, then $\gamma_1 = \gamma_2$ in $\Omega$. Furthermore, extending $\gamma$ to $W^{2, p}(\mathbb{R}^2)$ with $\gamma \equiv 1$ outside a bounded smooth domain, the planar CGO solution $\psi(\cdot, k) = e^{i k z} \mu(\cdot, k)$ exists uniquely for every $k \in \mathbb{C} \setminus \{0\}$ (no exceptional points), $\Lambda_\gamma$ determines $\psi(\cdot, k)|_{\partial\Omega}$ and $\mathbf{t}(k)$ for every $k \ne 0$, $\mu$ satisfies the $\bar\partial_k$-equation

$$
\frac{\partial \mu}{\partial \bar{k}}(z, k) = \frac{1}{4\pi \bar{k}}\, \mathbf{t}(k)\, e^{-i(k z + \bar{k}\bar{z})}\, \overline{\mu(z, k)} \qquad (k \in \mathbb{C} \setminus \{0\}),
$$

and solving it recovers $\gamma^{1/2}(z) = \lim_{k \to 0} \mu(z, k)$.

## Expansion

Decompose Nachman's theorem into four self-contained sub-results: (1) absence of exceptional points for conductivity-type potentials $q = \gamma^{-1/2} \Delta(\gamma^{1/2})$ (existence and uniqueness of $\mu(\cdot, k)$ for every nonzero $k \in \mathbb{C}$ via a Vekua-type generalized analytic factorization) and derivation of the Beals–Coifman–Nachman $\bar\partial_k$-equation; (2) determination of $\psi(\cdot, k)|_{\partial\Omega}$ from $\Lambda_\gamma$ via the uniquely solvable Faddeev single-layer boundary integral equation $(I + S_k(\Lambda_\gamma - \Lambda_1))\psi|_{\partial\Omega} = e^{ikz}|_{\partial\Omega}$; (3) Alessandrini-type boundary integral recovery of $\mathbf{t}(k) = \int_{\partial\Omega} e^{i\bar{k}\bar{z}}(\Lambda_\gamma - \Lambda_1)\psi(z, k)\, ds(z)$; and (4) global solvability of the $\bar\partial_k$ integral equation and justification of the low-frequency limit $\lim_{k \to 0} \mu(z, k) = \gamma^{1/2}(z)$.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Nachman's planar CGO solutions and $\bar\partial$ scattering transform](planar-dbar-scattering-transform.md)
- [Planar domains with Lipschitz boundary](../regularity-of-domain-boundaries/has-lipschitz-boundary.md)

## Proof depends on

- [Nachman's planar CGO solutions and $\bar\partial$ scattering transform](planar-dbar-scattering-transform.md)
- [Liouville reduction from conductivity to the Schrödinger equation](liouville-reduction-to-schrodinger.md)
- [Boundary determination of conductivity and normal derivatives](boundary-determination-of-conductivity.md)

## Sources

- A. I. Nachman, [*Global uniqueness for a two-dimensional inverse boundary value problem*](https://doi.org/10.2307/2118653), Ann. of Math. 143(1) (1996), 71–96: Theorem 1 and Sections 2–6.

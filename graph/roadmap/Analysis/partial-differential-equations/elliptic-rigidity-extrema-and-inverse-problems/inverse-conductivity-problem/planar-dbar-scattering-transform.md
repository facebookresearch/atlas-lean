# Nachman's planar CGO solutions and $\bar\partial$ scattering transform

In dimension $d = 2$, Nachman replaces large-$|\zeta|$ asymptotics by a family of planar CGO solutions $\psi(z, k) = e^{i k z} \mu(z, k)$ for spectral parameters $k \in \mathbb{C} \setminus \{0\}$ together with their non-physical scattering transform $\mathbf{t}(k)$.

Identify $\mathbb{R}^2 \cong \mathbb{C}$ via $z = x_1 + i x_2$, let $1 < p < 2$, and let $\gamma \in W^{2, p}(\mathbb{R}^2)$ be a real-valued strictly positive conductivity ($\gamma \ge \gamma_{\min} > 0$) such that $\gamma - 1$ is compactly supported, with associated conductivity-type potential $q := \gamma^{-1/2} \Delta(\gamma^{1/2}) \in L^p(\mathbb{R}^2)$ of compact support. Set $\tilde{p} := 2 p / (2 - p) \in (2, \infty)$.

For a spectral parameter $k \in \mathbb{C} \setminus \{0\}$, a **Nachman planar CGO solution** at $k$ is a function $\psi(\cdot, k) = e^{i k z} \mu(\cdot, k)$ solving

$$
(-\Delta + q) \psi(\cdot, k) = 0 \text{ on } \mathbb{R}^2, \qquad \mu(\cdot, k) - 1 \in W^{1, \tilde{p}}(\mathbb{R}^2)
$$

(so in particular $\lim_{|z| \to \infty} (\mu(z, k) - 1) = 0$ by Sobolev embedding). Whenever a unique such solution $\psi(\cdot, k)$ exists at $k \in \mathbb{C} \setminus \{0\}$ (that is, $k$ is not an exceptional point), the **non-physical scattering transform** at $k$ is defined by

$$
\mathbf{t}(k) := \int_{\mathbb{R}^2} e^{i \bar{k} \bar{z}}\, q(z)\, \psi(z, k)\, dm(z),
$$

where $dm$ denotes two-dimensional Lebesgue measure. Existence of $\psi(\cdot, k)$ for every $k \in \mathbb{C} \setminus \{0\}$ and the Beals–Coifman–Nachman $\bar\partial_k$-equation coupling $\mu(z, k)$ to $\mathbf{t}(k)$ are key ingredients of [Nachman's 2D uniqueness theorem](nachman-global-uniqueness-d-eq-2.md).

## Depends on

- [Liouville reduction from conductivity to the Schrödinger equation](liouville-reduction-to-schrodinger.md)

## Proof depends on

None.

## Sources

- A. I. Nachman, [*Global uniqueness for a two-dimensional inverse boundary value problem*](https://doi.org/10.2307/2118653), Ann. of Math. 143(1) (1996), 71–96: Sections 1 and 2.

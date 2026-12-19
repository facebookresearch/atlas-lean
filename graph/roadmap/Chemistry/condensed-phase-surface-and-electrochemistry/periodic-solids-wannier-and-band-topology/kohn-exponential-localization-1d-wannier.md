# Kohn Exponential Localization of One-Dimensional Wannier Functions

In one dimension, the Bloch functions of an isolated band of a periodic Schrödinger operator can be chosen analytic and periodic in the quasi-momentum on a complex strip, so the corresponding Wannier function decays exponentially.

Let $a > 0$ and let $V \in L^{\infty}(\mathbb{R})$ be real-valued with $V(x+a) = V(x)$ for almost every $x$. Let $H = -\frac{d^2}{dx^2} + V$ on $L^2(\mathbb{R})$ and, for $k \in \mathbb{R}$, let $H(k) = (-i\frac{d}{dx} + k)^2 + V$ act on $L^2(\mathbb{R}/a\mathbb{Z})$ with periodic eigenvalues $E_1(k) \le E_2(k) \le \cdots$. Fix $n \ge 1$ and assume the band $E_n$ is isolated:

$$
\max_{k} E_{n-1}(k) < \min_{k} E_n(k) \quad \text{and} \quad \max_{k} E_n(k) < \min_{k} E_{n+1}(k),
$$

where the first inequality is omitted when $n = 1$. Then $E_n(k)$ is a simple eigenvalue of $H(k)$ for every real $k$, and there exist $h > 0$ and a family $k \mapsto \psi_k$ with the following properties.

1. For each $k$ with $\lvert \operatorname{Im} k \rvert < h$, the function $u_k(x) = e^{-ikx}\psi_k(x)$ is $a$-periodic, the map $k \mapsto u_k \in H^1(\mathbb{R}/a\mathbb{Z})$ is analytic on the strip $\lvert \operatorname{Im} k \rvert < h$, and for real $k$ the function $\psi_k$ is a Bloch eigenfunction, $H\psi_k = E_n(k)\psi_k$ with $\psi_k(x+a) = e^{ika}\psi_k(x)$ and $\int_0^a \lvert \psi_k \rvert^2 dx = 1$.
2. The family is periodic in quasi-momentum: $\psi_{k + 2\pi/a} = \psi_k$ on the strip.
3. The Wannier function

$$
w(x) = \frac{a}{2\pi} \int_{-\pi/a}^{\pi/a} \psi_k(x)\, dk
$$

satisfies, for every $h'$ with $0 < h' < h$, a bound $\lvert w(x) \rvert \le C_{h'} e^{-h'\lvert x \rvert}$ for all $x \in \mathbb{R}$, with a constant $C_{h'} < \infty$; moreover the translates $w(\cdot - ma)$, $m \in \mathbb{Z}$, form an orthonormal basis of the spectral subspace of $H$ for the band $E_n$.

## Context

Exponentially localized Wannier functions are the real-space building blocks of tight-binding models, maximally localized orbital methods and linear-scaling electronic structure in chemistry. Kohn's theorem is the first proof that the band of an insulator can be represented by a chemically meaningful localized orbital.

## Depends on

None.

## Proof depends on

- [Bloch–Floquet Decomposition and Thomas Absolute Continuity of Periodic Schrödinger Spectra](periodic-schrodinger-absolute-continuity.md)

## Expansion

Simplicity of $E_n(k)$ for real $k$ follows from one-dimensional ODE theory: the Floquet discriminant has at most two Bloch solutions per energy and band degeneracies occur only at band edges, which isolation excludes. The family $H(k)$ extends to an analytic family of type (A) in complex $k$, and the Riesz projection $P(k) = \frac{1}{2\pi i}\oint_{\Gamma}(z - H(k))^{-1}dz$ around the isolated band is analytic on a strip $\lvert \operatorname{Im} k \rvert < h$ and satisfies $P(k + 2\pi/a) = e^{-2\pi i x/a}P(k)e^{2\pi i x/a}$. Since $P(k)$ has rank one, an analytic periodic section exists: over a one-dimensional base every analytic line bundle is trivial, which can be made explicit by parallel transport along $\operatorname{Re} k$ followed by a phase correction that removes the Zak holonomy. The decay bound follows by shifting the contour of the $k$-integral to $\operatorname{Im} k = \pm h'$, using periodicity to cancel the vertical edges and the Sobolev embedding $H^1 \subset L^{\infty}$ in one dimension to bound $u_k$ uniformly. Prerequisites include Floquet theory for Hill's equation, analytic Riesz projections, and triviality of analytic line bundles over the circle.

## Sources

- [W. Kohn, Analytic properties of Bloch waves and Wannier functions, Phys. Rev. 115 (1959) 809–821](https://doi.org/10.1103/PhysRev.115.809)
- [G. Nenciu, Existence of the exponentially localised Wannier functions, Commun. Math. Phys. 91 (1983) 81–85](https://doi.org/10.1007/BF01206052)

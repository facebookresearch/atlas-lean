# Pullback of holomorphic $1$-forms along an Abel–Jacobi map

Let $X$ be a compact Riemann surface with
[Jacobian](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/jacobian.md) $J(X)$, let $D_{J(X)}$ be the
complex vector space of holomorphic $1$-forms on $J(X)$ and $\Omega^1(X)$ that of holomorphic differentials on $X$, and
for $P \in X$ let $\varphi_P \colon X \to J(X)$ be the
[Abel–Jacobi map](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/of-curve.md) based at $P$. In the classical model, the
period map $\gamma \mapsto (\omega \mapsto \int_\gamma \omega)$ embeds $H_1(X, \mathbb{Z})$ as a lattice in the dual space
$\Omega^1(X)^\vee$, and

$$J(X) = \Omega^1(X)^\vee / H_1(X, \mathbb{Z}),$$

a complex torus whose tangent space at the origin is $\Omega^1(X)^\vee$, with $\varphi_P(Q)$ the class of
$\omega \mapsto \int_P^Q \omega$. The pullback of holomorphic $1$-forms

$$\varphi_P^* \colon D_{J(X)} \to \Omega^1(X)$$

does not depend on $P$, as the holomorphic $1$-forms on $J(X)$ are invariant under translation.

## Depends on

- [Jacobian of a compact Riemann surface](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/jacobian.md),
  for $J(X)$
- [Abel–Jacobi map](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/of-curve.md), for $\varphi_P$
- [The Abel–Jacobi map is holomorphic](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/of-curve-cont-mdiff.md), for the
  pullback of holomorphic $1$-forms along $\varphi_P$

## Proof depends on

- [Abel–Jacobi map](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/of-curve.md), for the maps
  $\varphi_P$ and $\varphi_{P'}$, which differ by a translation of $J(X)$
- [The Jacobian of a compact Riemann surface and the Jacobian variety of a curve](analytic-jacobian-and-the-jacobian-variety.md),
  by which $J(X)$ is a complex abelian variety
- [Translation invariance and evaluation of holomorphic $1$-forms](../invariant-forms-and-evaluation.md),
  for the invariance under translation

## Expansion

This node is still to be broken down. A good expansion states and links:

- the classical model of $J(X)$ by periods: the embedding of $H_1(X, \mathbb{Z})$ as a lattice in $\Omega^1(X)^\vee$ (the
  Abel–Jacobi theorem), the tangent space $\Omega^1(X)^\vee$ of the quotient at the origin, and $\varphi_P$ by
  integration;
- the invariance under translation of the holomorphic $1$-forms on the complex torus $J(X)$, whose pullbacks to the
  covering space $\Omega^1(X)^\vee$ have constant coefficients in linear coordinates;
- the independence of $P$: $\varphi_{P'}$ is $\varphi_P$ followed by a translation of $J(X)$, which fixes every
  holomorphic $1$-form.

## Sources

- Shimura (1973), as cited on the page on [weight-two cusp forms as holomorphic $1$-forms](../cusp-forms-as-one-forms-on-the-modular-jacobian.md):
  §1, p. 525, and §3, p. 530 (not read; unverified), for the pullback along a canonical map of
  $\mathfrak{H}^*/\Gamma$ into its Jacobian $J$, and for the classical model there: $J$ as the tangent space at the origin modulo a
  lattice, with the canonical map induced by $z \mapsto \varphi_z$, $\varphi_z(\mu(g)) = \int_{z_0}^z g(z)\,dz$.
- K. A. Ribet and W. A. Stein, *Lectures on Modular Forms and Hecke Operators*, version of January 12, 2017,
  <https://wstein.org/books/ribet-stein/main.pdf>: §13.5.3, p. 124 (the classical model: integration gives a homomorphism
  $\Phi$ from $H_1(X, \mathbb{Z})$ to the dual $V$ of the holomorphic differentials, whose image $L$ is a lattice by Theorem
  13.5.2, the Abel–Jacobi theorem; $J = V/L$ is the Jacobian of $X$, and for $P \in X$ the functionals
  $\omega \mapsto \int_P^Q \omega$ give the map of $X$ into $J$); §13.2, p. 112 (the tangent space of a complex torus $V/L$ at
  $0$ is canonically $V$); §12.5.1, p. 103 (the map from the cotangent space of $J(X)$ to the holomorphic differentials
  on $X$ does not depend on the chosen point, because the differentials on $J(X)$ are invariant under translation).
- J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017),
  <https://www.jmilne.org/math/CourseNotes/MF.pdf>: p. 115 (for a curve $C$ over $\mathbb{C}$, the map
  $\gamma \mapsto (\omega \mapsto \int_\gamma \omega)$ identifies $H_1(C, \mathbb{Z})$ with a lattice in $\Omega^1(C)^\vee$; there is a
  unique abelian variety $J$ over $\mathbb{C}$ with $J(\mathbb{C}) = \Omega^1(C)^\vee / H_1(C, \mathbb{Z})$, and its tangent space at
  the origin is $\Omega^1(C)^\vee$).

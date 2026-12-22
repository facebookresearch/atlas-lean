# Local invariant manifolds and homoclinic intersection for the FitzHugh-Nagumo pulse

Fix $\epsilon = 1/100$, $\gamma = 5$, $a = 1/10$, and $f(r) = r(r - a)(1 - r)$. In the ordered coordinates $\phi = (\phi_1', \phi_1, \phi_2)^T$, the travelling-wave system on $\mathbb{R}$ is

$$\partial_y \phi = DX(0)\phi + B(\phi_1), \qquad DX(0) = \begin{pmatrix} -c & a & 1 \\ 1 & 0 & 0 \\ 0 & -c^{-1}\epsilon & c^{-1}\epsilon\gamma \end{pmatrix}, \qquad B(\phi_1) = \begin{pmatrix} -f(\phi_1) - a\phi_1 \\ 0 \\ 0 \end{pmatrix}.$$

Set $\rho = 2^{-5}$, $\varrho = 2^{-96}$, $R = 1$, and $c_0 = 0.4703362702\ldots$. Let $\mathcal{B}$ be the [complete](../../../../../Topology/uniform-spaces/complete-space.md) [normed vector space](../../../../../Analysis/banach-spaces/normed-spaces/normed-space.md) of functions $g(c) = \sum_{n \ge 0} g_n (c - c_0)^n$ analytic on $|c - c_0| < \varrho$ with finite [norm](../../../../../Analysis/banach-spaces/normed-spaces/normed-space.md) $\lVert g \rVert = \sum_{n \ge 0} |g_n| \varrho^n$, and let $\mathcal{A}_\rho^2$ be the complete normed vector space of $\mathcal{B}$-valued analytic functions $h(s_1, s_2) = \sum_{k,m \ge 0} h_{k,m} s_1^k s_2^m$ on the polydisk $\mathcal{D}_\rho^2 = \{(s_1, s_2) \in \mathbb{C}^2 : |s_1|, |s_2| < \rho\}$ with finite norm $\lVert h \rVert_\rho = \sum_{k,m \ge 0} \lVert h_{k,m} \rVert \rho^{k+m}$.

For $|c - c_0| < \varrho$, let $\mu_0(c)$ be the negative real [eigenvalue](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of $DX(0)$ with [eigenvector](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md) $\mathrm{U}_0(c)$ normalized so its second component is $1$, and let $\nu_0(c), \bar\nu_0(c)$ be the complex conjugate eigenvalues with positive real part and eigenvectors $\mathrm{V}_0(c), \bar{\mathrm{V}}_0(c)$ normalized so their second components are $1$. Write $\phi^s(c, y) = \ell^s(c, r) + Z^s(c, r)$ ($r = e^{\mu_0(c)y}$, $\ell^s(c, r) = r\mathrm{U}_0(c)$) for the local one-dimensional stable manifold $\mathcal{W}_c^s$ solving $(\partial_y - DX(0))Z^s = B(\ell_1^s + Z_1^s)$ ($\partial_y = \mu_0 r \partial_r$, $Z^s(c, r) = \mathcal{O}(r^2)$), and $\Phi^u(c, s_1, s_2) = \ell^u(c, s_1, s_2) + Z^u(c, s_1, s_2)$ ($\ell^u(c, s_1, s_2) = s_1\mathrm{V}_0(c) + s_2\bar{\mathrm{V}}_0(c)$) for the local two-dimensional unstable manifold $\mathcal{W}_c^u$ solving $(\partial_y - DX(0))Z^u = B(\ell_1^u + Z_1^u)$ ($\partial_y = \nu_0 s_1 \partial_{s_1} + \bar\nu_0 s_2 \partial_{s_2}$, $Z^u$ with zero constant and linear terms). Define the intersection map

$$\Upsilon(c, \sigma, \tau) = \Phi^u(c, \sigma + i\tau, \sigma - i\tau) - \phi^s(c, -43).$$

Then for $c_0 - \varrho < c < c_0 + \varrho$, the eigenvalues of $DX(0)$ satisfy $\mu_0 = -0.6628889605\ldots$ and $\nu_0 = 0.1494298049\ldots - i\cdot 0.1605660907\ldots$; the components $Z_j^u$ defining the unstable manifold belong to $\mathcal{A}_\rho^2$; $y \mapsto \phi^s(\cdot, y)$ extends to a real-analytic function on $(-45, +\infty)$ with values in $\mathcal{B}$; and $\Upsilon$ is well defined and [Fréchet differentiable](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) on $|c - c_0| < \varrho$ and $|\sigma + i\tau| < \rho$, admitting a cube in this domain on which $\Upsilon$ has a unique zero, with $|c - c_0| < 2^{-172}$ on that cube.

## Depends on

- [Normed vector space](../../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../../../../Topology/uniform-spaces/complete-space.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Expansion

- Define a real-analytic function on an open interval with values in a Banach space $\mathcal{B}$ as a function locally represented by a convergent power series with coefficients in $\mathcal{B}$ (used without definition in Arioli and Koch 2015, Section 2.2).
- Define the local one-dimensional stable invariant manifold $\mathcal{W}_c^s$ of the hyperbolic equilibrium $0$ as the curve parametrized by $\phi^s(c, y) = \ell^s(c, r) + Z^s(c, r)$ with $r = e^{\mu_0(c)y}$ and $Z^s(c, r) = \mathcal{O}(r^2)$ solving $(\partial_y - DX(0))Z^s = B(\ell_1^s + Z_1^s)$ (Arioli and Koch 2015, Section 2.2, Equations (2.17)–(2.19)).
- Define the local two-dimensional unstable invariant manifold $\mathcal{W}_c^u$ of the hyperbolic equilibrium $0$ as the surface parametrized by $\Phi^u(c, s_1, s_2) = \ell^u(c, s_1, s_2) + Z^u(c, s_1, s_2)$ with zero constant and linear terms in $Z^u$ solving $(\partial_y - DX(0))Z^u = B(\ell_1^u + Z_1^u)$ (Arioli and Koch 2015, Section 2.2, Equations (2.20)–(2.22)).
- Prove that for $|c - c_0| < 2^{-96}$ with $c_0 = 0.4703362702\ldots$, the eigenvalues of $DX(0)$ satisfy $\mu_0 = -0.6628889605\ldots$ and $\nu_0 = 0.1494298049\ldots - i\cdot 0.1605660907\ldots$ (Arioli and Koch 2015, Section 5.2).
- Prove that the components $Z_j^u$ of the unique formal power-series solution of $(\partial_y - DX(0))Z^u = B(\ell_1^u + Z_1^u)$ belong to $\mathcal{A}_\rho^2$ with $\rho = 2^{-5}$ (Arioli and Koch 2015, Section 5.2).
- Prove that $Z^s(c, r)$ converges on a disk containing $r = e^{\mu_0(c) y_0}$ ($y_0 = 5/2$) and that $y \mapsto \phi^s(\cdot, y)$ extends to a real-analytic function on $(-45, +\infty)$ with values in $\mathcal{B}$ (Arioli and Koch 2015, Section 5.2).
- Prove that $\Upsilon(c, \sigma, \tau) = \Phi^u(c, \sigma + i\tau, \sigma - i\tau) - \phi^s(c, -43)$ has a unique zero in a cube inside $\{|c - c_0| < 2^{-96},\ |\sigma + i\tau| < 2^{-5}\}$ satisfying $|c - c_0| < 2^{-172}$ (Arioli and Koch 2015, Section 5.2).

## Sources

- G. Arioli and H. Koch, *Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation*, Nonlinear Anal. 113 (2015), 51–70, Section 2.2, Eqs. (2.15)–(2.25) and Lemma 2.2, Section 5.2, and Ref. [37] (`mp_arc 13-91`, `ftp://ftp.ma.utexas.edu/pub/papers/koch/fhn/index.html`), <https://doi.org/10.1016/j.na.2014.09.023>.
- Source misprint note: p. 8 prints "local stable manifold $\mathcal{W}_c^s$" twice where the second refers to $\mathcal{W}_c^u$, and prints "periodic pulse" for "homoclinic pulse" in the closing sentence after Lemma 2.2.

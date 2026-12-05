# Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle

A one-dimensional discrete quasiperiodic Schrödinger operator on $\ell^2(\mathbb{Z})$ perturbs the discrete Laplacian by a real-analytic sampling potential $\lambda v(\theta + n\omega)$; its eigenvalue equation is encoded by an $\mathrm{SL}_2(\mathbb{R})$ transfer-matrix cocycle.

Let $v : \mathbb{T} \to \mathbb{R}$ be a real-analytic potential on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ extending holomorphically to a strip $|\mathrm{Im}\,z| < \rho$ ($\rho > 0$), let $\lambda > 0$ be the coupling constant, let $\omega \in \mathbb{T}$ be the frequency, and let $\theta \in \mathbb{T}$ be the phase.

The discrete one-dimensional quasiperiodic Schrödinger operator $H_{\theta, \omega} : \ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ is the bounded self-adjoint operator defined by

$$(H_{\theta, \omega} \psi)(n) = \psi(n + 1) + \psi(n - 1) + \lambda v(\theta + n \omega) \psi(n), \qquad n \in \mathbb{Z}.$$

For any real energy $E \in \mathbb{R}$, a formal solution $\psi : \mathbb{Z} \to \mathbb{C}$ of the eigenvalue equation $H_{\theta, \omega} \psi = E \psi$ satisfies the first-order recurrence

$$\begin{pmatrix} \psi(n + 1) \\ \psi(n) \end{pmatrix} = A(\theta + n\omega, E) \begin{pmatrix} \psi(n) \\ \psi(n - 1) \end{pmatrix}, \qquad A(x, E) = \begin{pmatrix} E - \lambda v(x) & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R}).$$

For each integer $N \ge 1$, the $N$-step transfer-matrix cocycle is the ordered matrix product

$$M_N(\theta, \omega, E) = \prod_{k = N - 1}^{0} A(\theta + k\omega, E) = A(\theta + (N-1)\omega, E) \cdots A(\theta, E) \in \mathrm{SL}_2(\mathbb{R}).$$

## Depends on

- [The sequence space $\ell^2(\mathbb{Z})$](../spectral-theory/almost-mathieu-operator/ell-two.md)
- [Almost Mathieu operator](../spectral-theory/almost-mathieu-operator/is-almost-mathieu-operator.md)

## Proof depends on

None.

## Sources

- J. Bourgain, *Green's Function Estimates for Lattice Schrödinger Operators and Applications*, Princeton University Press (2005), [DOI: 10.1515/9781400837144](https://doi.org/10.1515/9781400837144).
- J. Bourgain and M. Goldstein, *On nonperturbative localization with quasi-periodic potential*, Ann. of Math. 152(3) (2000), 835–879, §1, [DOI: 10.2307/2661356](https://doi.org/10.2307/2661356).

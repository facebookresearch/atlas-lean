# Bourgain–Goldstein non-perturbative Anderson localization

For any nonconstant real-analytic potential $v$ and fixed phase $\theta_0$, on any energy interval where the Lyapunov exponent is uniformly positive, $H_{\theta_0, \omega}$ exhibits pure point spectrum with exponentially decaying eigenfunctions for a.e. $\omega$.

Let $v : \mathbb{T} \to \mathbb{R}$ be a nonconstant real-analytic function, let $\lambda > 0$, fix any phase $\theta_0 \in \mathbb{T}$, and let $I \subseteq \mathbb{R}$ be a closed interval (possibly $I = \mathbb{R}$, as holds for all sufficiently large coupling $\lambda > \lambda_0(v)$) on which the Lyapunov exponent satisfies $L(\omega, E) \ge c_0 > 0$ uniformly over $(\omega, E) \in \mathbb{T} \times I$.

Then there exists a measurable set $\Omega \subseteq \mathbb{T}$ of full Lebesgue measure ($\mathrm{mes}(\Omega) = 1$, depending on $\theta_0, v, \lambda, I$) such that for every frequency $\omega \in \Omega$, the operator $H_{\theta_0, \omega}$ on $\ell^2(\mathbb{Z})$ exhibits Anderson localization on $I$:

1. the spectral subspace of $H_{\theta_0, \omega}$ corresponding to $I$ is the closed linear span of its $\ell^2(\mathbb{Z})$ eigenvectors with eigenvalues in $I$ (in particular, $H_{\theta_0, \omega}$ has pure point spectrum on $I$);
2. every normalized eigenvector $\psi \in \ell^2(\mathbb{Z})$ with eigenvalue $E \in I$ decays exponentially at infinity: there exist $C_\psi > 0$ and $\gamma > 0$ such that $|\psi(n)| \le C_\psi e^{-\gamma |n|}$ for all $n \in \mathbb{Z}$.

## Depends on

- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)
- [Lyapunov exponent of a quasiperiodic Schrödinger cocycle](lyapunov-exponent-schrodinger-cocycle.md)

## Proof depends on

- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)
- [Lyapunov exponent of a quasiperiodic Schrödinger cocycle](lyapunov-exponent-schrodinger-cocycle.md)
- [Diophantine frequency condition on the circle](diophantine-frequency-condition.md)
- [Bourgain–Goldstein large deviation theorem for analytic cocycles](bourgain-goldstein-large-deviation-theorem.md)
- [Off-diagonal exponential decay of finite-volume Green's functions](green-function-exponential-decay-sublinear-resonances.md)

## Expansion

Decompose the Bourgain–Goldstein localization proof into: (1) Shnol's generalized eigenfunction criterion reducing Anderson localization to exponential decay of every polynomially bounded solution $H_{\theta_0, \omega} \psi = E \psi$ ($E \in I$), (2) semi-algebraic approximation of the resonant phase sets $\Omega_N(E)$ from analyticity of $v$ via Weierstrass preparation, (3) elimination of double resonances across disjoint boxes by excising a small set of frequencies $\omega$ via complexity bounds for intersections of semi-algebraic sets with shifted lines, and (4) resolvent-identity patching (multi-scale analysis) deducing exponential decay of $\psi(n)$ at all large $|n|$.

## Remarks

For the almost Mathieu potential $v(\theta) = 2\cos(2\pi\theta)$, Anderson localization complements the Cantor-spectrum structure established in the [Ten Martini theorem (Avila–Jitomirskaya)](../spectral-theory/almost-mathieu-operator/ten-martini-problem.md).

## Sources

- J. Bourgain and M. Goldstein, *On nonperturbative localization with quasi-periodic potential*, Ann. of Math. 152(3) (2000), 835–879, Theorem 1.1, [DOI: 10.2307/2661356](https://doi.org/10.2307/2661356).
- J. Bourgain, *Green's Function Estimates for Lattice Schrödinger Operators and Applications*, Princeton University Press (2005), Theorem 10.1, [DOI: 10.1515/9781400837144](https://doi.org/10.1515/9781400837144).

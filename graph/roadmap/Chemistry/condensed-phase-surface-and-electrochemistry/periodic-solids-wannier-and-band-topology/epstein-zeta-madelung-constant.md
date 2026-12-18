# Epstein Zeta Analytic Continuation of Madelung Lattice Constants

The Epstein zeta function of a positive-definite quadratic form continues meromorphically to the whole plane with a single simple pole and satisfies a theta functional equation; charge-neutral twisted versions are entire, and their values give Madelung constants such as that of rock salt.

Let $d \ge 1$, let $A$ be a real symmetric positive-definite $d \times d$ matrix, $Q(\mathbf{m}) = \mathbf{m}^{\top}A\mathbf{m}$ and $Q^{\ast}(\mathbf{m}) = \mathbf{m}^{\top}A^{-1}\mathbf{m}$ for $\mathbf{m} \in \mathbb{Z}^d$. Define the Epstein zeta function

$$
Z_Q(s) = \sum_{\mathbf{m} \in \mathbb{Z}^d \setminus \{0\}} Q(\mathbf{m})^{-s}.
$$

1. (Convergence.) The series converges absolutely and locally uniformly on $\operatorname{Re}s > d/2$, and defines a holomorphic function there.
2. (Continuation.) $Z_Q$ extends to a meromorphic function on $\mathbb{C}$ whose only pole is a simple pole at $s = d/2$ with residue $\pi^{d/2}/\big(\Gamma(d/2)\sqrt{\det A}\big)$.
3. (Functional equation.) With $\Lambda_Q(s) = \pi^{-s}\Gamma(s)Z_Q(s)$, for all $s \in \mathbb{C}$ away from poles,

    $$
    \Lambda_Q(s) = (\det A)^{-1/2}\,\Lambda_{Q^{\ast}}\!\left(\frac d2 - s\right).
    $$

4. (Neutral charge distributions.) Let $\Lambda' \subseteq \mathbb{Z}^d$ be a sublattice of finite index and let $\chi : \mathbb{Z}^d \to \mathbb{C}$ be $\Lambda'$-periodic with $\sum_{\mathbf{m} \in \mathbb{Z}^d/\Lambda'}\chi(\mathbf{m}) = 0$ (a neutral unit cell). Then $Z_{Q,\chi}(s) = \sum_{\mathbf{m} \ne 0}\chi(\mathbf{m})Q(\mathbf{m})^{-s}$, absolutely convergent for $\operatorname{Re}s > d/2$, extends to an entire function of $s$.
5. (Rock salt.) For $d = 3$, $Q(\mathbf{m}) = \lvert\mathbf{m}\rvert^2$ and $\chi(\mathbf{m}) = (-1)^{m_1+m_2+m_3}$, the expanding-cube partial sums converge and

$$
\lim_{N \to \infty}\sum_{0 < \lVert\mathbf{m}\rVert_\infty \le N}\frac{(-1)^{m_1+m_2+m_3}}{\lvert\mathbf{m}\rvert} = Z_{Q,\chi}\!\left(\tfrac12\right) = -M_{\mathrm{NaCl}},
$$

where the Madelung constant of the rock-salt structure is $M_{\mathrm{NaCl}} = 1.747564594\ldots$.

## Context

Madelung constants give the electrostatic lattice energy of ionic crystals, entering the Born–Landé and Born–Mayer lattice-energy equations and Born–Haber cycles. Their defining Coulomb sums converge only conditionally, and the Epstein zeta function supplies the canonical, summation-independent values used in Ewald methods.

## Depends on

None.

## Proof depends on

None.

## Expansion

Absolute convergence follows by comparing $Q(\mathbf{m})$ with $\lvert\mathbf{m}\rvert^2$ and counting lattice points in shells. The continuation and functional equation follow from the Mellin representation $\Lambda_Q(s) = \int_0^{\infty}(\theta_Q(t) - 1)t^{s-1}dt$ with $\theta_Q(t) = \sum_{\mathbf{m}}e^{-\pi tQ(\mathbf{m})}$, split at $t = 1$ and transformed by the Poisson summation identity $\theta_Q(t) = (\det A)^{-1/2}t^{-d/2}\theta_{Q^{\ast}}(1/t)$, which isolates the poles $(\det A)^{-1/2}/(s - d/2)$ and $-1/s$ of $\Lambda_Q$. For neutral $\chi$, finite Fourier analysis on $\mathbb{Z}^d/\Lambda'$ writes $\chi$ as a combination of characters $e^{2\pi i\boldsymbol{\xi}\cdot\mathbf{m}}$ with $\boldsymbol{\xi} \notin \mathbb{Z}^d$, whose twisted theta functions decay exponentially as $t \to 0$, so no pole at $d/2$ appears and the pole of $\Gamma(s)$ cancels the one at $s = 0$. The rock-salt statement additionally requires showing that cube partial sums converge to the analytically continued value, for example by comparing cube sums with smoothed (Ewald- or theta-regularized) sums and controlling face and edge contributions. Prerequisites include multidimensional Poisson summation for Gaussians, Mellin transforms, finite Fourier analysis on finite abelian groups, and the cube-summation convergence estimate.

## Sources

- [P. Epstein, Zur Theorie allgemeiner Zetafunctionen, Math. Ann. 56 (1903) 615–644](https://doi.org/10.1007/BF01444309)
- [J. M. Borwein, M. L. Glasser, R. C. McPhedran, J. G. Wan, I. J. Zucker, Lattice Sums Then and Now, Cambridge University Press (2013), Ch. 1](https://doi.org/10.1017/CBO9781139626804)

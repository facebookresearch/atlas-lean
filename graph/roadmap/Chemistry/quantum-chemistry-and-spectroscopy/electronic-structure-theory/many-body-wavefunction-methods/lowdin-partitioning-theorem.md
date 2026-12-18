# Lowdin Partitioning Theorem

Away from the spectrum of the projected complement, an energy is an eigenvalue of a Hamiltonian exactly when it is an eigenvalue of the energy-dependent effective Hamiltonian on the model space, and in a one-dimensional model space this yields bracketing bounds.

Let $\mathcal{H}$ be a finite-dimensional complex inner-product space, $H$ a Hermitian operator on $\mathcal{H}$, $P$ an orthogonal projector and $Q = 1 - P$. Let $H_{QQ}$ denote the restriction of $QHQ$ to the range of $Q$, and let $E \in \mathbb{R}$ not be an eigenvalue of $H_{QQ}$. Define the effective operator on the range of $P$

$$
H_{\mathrm{eff}}(E) = PHP + PHQ \, (E - H_{QQ})^{-1} \, QHP .
$$

**Theorem (partitioning).** For $E$ not an eigenvalue of $H_{QQ}$, $E$ is an eigenvalue of $H$ if and only if $E$ is an eigenvalue of $H_{\mathrm{eff}}(E)$. More precisely, the map $\varphi \mapsto \varphi + (E - H_{QQ})^{-1} QHP \varphi$ is a linear bijection from $\ker(H_{\mathrm{eff}}(E) - E)$ onto $\ker(H - E)$, with inverse $\psi \mapsto P\psi$; in particular every eigenvector of $H$ with eigenvalue $E$ has nonzero $P$-component.

**Theorem (bracketing).** Let $P = |\varphi\rangle\langle\varphi|$ with $\|\varphi\| = 1$ and put $f(E) = \langle \varphi | H_{\mathrm{eff}}(E) | \varphi \rangle$. On every open interval $I \subset \mathbb{R}$ containing no eigenvalue of $H_{QQ}$, the function $f$ is real, differentiable and nonincreasing, since $f'(E) = -\| (E - H_{QQ})^{-1} QH\varphi \|^2$. If $E \in I$ and the closed interval with endpoints $E$ and $f(E)$ is contained in $I$, then this interval contains an eigenvalue of $H$.

## Context

Partitioning is the exact Schur-complement reduction behind effective Hamiltonians, quasidegenerate perturbation theory, Feshbach projection and downfolding of large configuration-interaction problems. The bracketing consequence lets one iterate $E \mapsto f(E)$ to trap individual eigenvalues between computable bounds.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing $\psi = P\psi + Q\psi$, the eigenvalue equation splits into $PHP\psi + PHQ\psi = EP\psi$ and $QHP\psi + QHQ\psi = EQ\psi$; the second solves uniquely for $Q\psi = (E - H_{QQ})^{-1} QHP\psi$, and substituting into the first gives the effective eigenvalue equation, while $P\psi = 0$ would force $Q\psi$ to be an eigenvector of $H_{QQ}$ with eigenvalue $E$. For bracketing, $g(t) = f(t) - t$ is continuous and strictly decreasing on $I$; if $E \le f(E)$ then $g(E) \ge 0$ and $g(f(E)) = f(f(E)) - f(E) \le 0$ by monotonicity, so the intermediate value theorem gives a fixed point of $f$ between them, which is an eigenvalue of $H$ by the partitioning theorem, and symmetrically if $E > f(E)$. The prerequisites for a fully rigorous proof are block decomposition of operators by complementary projectors, invertibility of $E - H_{QQ}$ off its spectrum, the derivative of the resolvent, and the intermediate value theorem.

## Sources

- [P.-O. Lowdin, Studies in perturbation theory IV. Solution of eigenvalue problem by projection operator formalism, J. Math. Phys. 3 (1962) 969-982](https://doi.org/10.1063/1.1724312)

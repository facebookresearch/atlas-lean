# Wigner 2n+1 Rule

For a Hermitian perturbation of a nondegenerate eigenvalue, the wave function through order $n$ determines the energy through order $2n+1$; the same holds for any energy functional that is stationary in its parameters.

Let $\mathcal{H}$ be a finite-dimensional complex inner-product space, let $H_0$ and $V$ be Hermitian operators on $\mathcal{H}$, and let $E_0$ be a simple eigenvalue of $H_0$ with normalized eigenvector $\psi^{(0)}$. For $\lambda$ in a real neighborhood $I$ of $0$, let $E(\lambda)$ be the real-analytic eigenvalue branch of $H(\lambda) = H_0 + \lambda V$ with $E(0) = E_0$, and let $\psi(\lambda) = \sum_{k \ge 0} \lambda^k \psi^{(k)}$ be an analytic eigenvector branch with $\psi(0) = \psi^{(0)}$. For $n \ge 0$ put $\psi_{[n]}(\lambda) = \sum_{k=0}^{n} \lambda^k \psi^{(k)}$.

**Theorem (wave-function form).** For every $n \ge 0$ there are $\delta > 0$ and $C \ge 0$ such that $\psi_{[n]}(\lambda) \neq 0$ and

$$
\left| \frac{\langle \psi_{[n]}(\lambda) | H(\lambda) | \psi_{[n]}(\lambda) \rangle}{\langle \psi_{[n]}(\lambda) | \psi_{[n]}(\lambda) \rangle} - E(\lambda) \right| \le C |\lambda|^{2n+2} \qquad \text{for } |\lambda| < \delta .
$$

Consequently the Taylor coefficients $E^{(0)},\dots,E^{(2n+1)}$ of $E(\lambda)$ are determined by $H_0$, $V$ and $\psi^{(0)},\dots,\psi^{(n)}$. For example, with intermediate normalization $\langle \psi^{(0)} | \psi^{(k)} \rangle = 0$ for $k \ge 1$, one has $E^{(3)} = \langle \psi^{(1)} | V - E^{(1)} | \psi^{(1)} \rangle$ with $E^{(1)} = \langle \psi^{(0)} | V | \psi^{(0)} \rangle$.

**Theorem (variational form).** Let $F : I \times \mathbb{R}^m \to \mathbb{R}$ be of class $C^{2n+2}$ and let $c : I \to \mathbb{R}^m$ be of class $C^{2n+2}$ with $\partial_c F(\lambda, c(\lambda)) = 0$ for all $\lambda \in I$, and set $\mathcal{E}(\lambda) = F(\lambda, c(\lambda))$. If $\tilde{c} : I \to \mathbb{R}^m$ is $C^{2n+2}$ with $\tilde{c}(\lambda) - c(\lambda) = O(\lambda^{n+1})$, then $F(\lambda, \tilde{c}(\lambda)) - \mathcal{E}(\lambda) = O(\lambda^{2n+2})$. Hence the derivatives $\mathcal{E}^{(k)}(0)$ for $0 \le k \le 2n+1$ depend only on $F$ and the derivatives $c^{(j)}(0)$ for $0 \le j \le n$.

## Context

The rule halves the work of high-order perturbation and response calculations: third-order energies need only first-order wave functions, and analytic energy derivatives of a variational method need parameter responses to only about half the derivative order.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $\psi_{[n]} = \psi - r$ with $r = O(\lambda^{n+1})$. Because $H(\lambda)$ is Hermitian and $(H - E)\psi = 0$, the Rayleigh quotient satisfies the exact identity $R(\psi - r) - E = \langle r | H - E | r \rangle / \| \psi - r \|^2$, whose numerator is $O(\lambda^{2n+2})$ and whose denominator tends to $\|\psi^{(0)}\|^2 = 1$. For the variational form, Taylor's theorem in $c$ with the stationarity condition gives $F(\lambda, c + d) - F(\lambda, c) = O(|d|^2)$ uniformly for $\lambda$ near $0$. Needed prerequisites are analytic perturbation theory for simple eigenvalues of Hermitian matrix families (existence of analytic eigenvalue and eigenvector branches), Taylor's theorem with uniform remainder, and the identification of a function's Taylor coefficients from an $O(\lambda^{2n+2})$ approximation.

## Sources

- [T. Helgaker, P. Jorgensen and J. Olsen, Molecular Electronic-Structure Theory, Wiley (2000), Sec. 4.2](https://doi.org/10.1002/9781119019572)

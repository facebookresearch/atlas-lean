# Rosen-Morse Potential Exact Spectrum

The Rosen-Morse potential, a hyperbolic-tangent step plus a squared hyperbolic-secant well, is exactly solvable: its bound-state energies form a finite explicit sequence obtained from the hypergeometric equation.

Let $m, d, C > 0$ and $B \in \mathbb{R}$, and consider on $L^2(\mathbb{R})$ the self-adjoint operator

$$
H = -\frac{\hbar^2}{2m}\frac{d^2}{dx^2} + B\tanh\frac{x}{d} - C\,\mathrm{sech}^2\frac{x}{d} .
$$

Let $s > 0$ be the positive root of $s(s+1) = 2mCd^2/\hbar^2$ and set $b = mBd^2/\hbar^2$. The essential spectrum of $H$ is $[-|B|, \infty)$, and the eigenvalues of $H$ below $-|B|$ are exactly

$$
E_n = -\frac{\hbar^2}{2md^2}\left[(s - n)^2 + \frac{b^2}{(s - n)^2}\right],
$$

for the integers $n$ with $0 \le n$ and $(s - n)^2 > |b|$, $s - n > 0$, that is $0 \le n < s - \sqrt{|b|}$. Each such eigenvalue is simple, and in the variable $y = \tanh(x/d)$ its eigenfunction is proportional to $(1-y)^{\alpha_+/2}(1+y)^{\alpha_-/2} P_n^{(\alpha_+,\alpha_-)}(y)$ with $\alpha_\pm = (s-n) \pm b/(s-n)$ and $P_n^{(\alpha,\beta)}$ the Jacobi polynomial.

## Context

Rosen and Morse introduced this potential to model inversion and bending vibrations of polyatomic molecules such as ammonia. It is one of the standard shape-invariant potentials whose exact spectra test approximate and algebraic methods.

## Depends on

None.

## Proof depends on

None.

## Expansion

The change of variable $y = \tanh(x/d)$ maps $\mathbb{R}$ to $(-1,1)$ and converts the eigenvalue equation into a Riemann-type equation with regular singular points $y = \pm 1$; the ansatz $(1-y)^{\alpha_+/2}(1+y)^{\alpha_-/2}w(y)$ with $\alpha_\pm$ fixed by the exponents $\tfrac{d}{\hbar}\sqrt{2m(\pm B - E)}$ at $y = \pm 1$ reduces it to the Jacobi (hypergeometric) equation. Square integrability requires both exponents positive and termination of the hypergeometric series, giving $w = P_n^{(\alpha_+,\alpha_-)}$ and $\alpha_+ + \alpha_- = 2(s-n)$, $\alpha_+ - \alpha_- = 2b/(s-n)$, which yields the energy formula; positivity of both $\alpha_\pm$ is equivalent to $(s-n)^2 > |b|$. Prerequisites: Jacobi polynomials and Gauss hypergeometric termination, Frobenius exponents at the endpoints, limit-point analysis, and the essential spectrum for potentials with distinct limits at $\pm\infty$.

## Sources

- N. Rosen, P. M. Morse, On the Vibrations of Polyatomic Molecules, Phys. Rev. 42, 210-217 (1932), [doi:10.1103/PhysRev.42.210](https://doi.org/10.1103/PhysRev.42.210)

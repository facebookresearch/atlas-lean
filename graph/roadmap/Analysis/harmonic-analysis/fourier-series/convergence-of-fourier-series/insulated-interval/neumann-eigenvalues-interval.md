# Neumann eigenvalues and eigenfunctions on [0, L]

Let $L>0$ and consider the eigenvalue problem

$$
X''+\lambda X=0,\quad X'(0)=0,\quad X'(L)=0,
$$

where $\lambda$ is a real number and $X$ is a function of $x$ with second derivative satisfying the equation and the two boundary conditions. A number $\lambda$ is an eigenvalue when there is a solution $X$, not identically zero, and such an $X$ is a corresponding eigenfunction. The only eigenvalues are

$$
\lambda_n=\frac{n^2\pi^2}{L^2}\qquad\text{for integers }n\geq0,
$$

where the corresponding [Neumann wavenumber](../../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/neumann-wavenumber.md) is $n\pi/L$ and eigenfunctions are the [sealed-end cosine mode](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/cos-mode.md) $\cos(n\pi x/L)$, including the constant eigenfunction. In particular, for $n=0$, $\lambda_0=0$ with eigenfunction $X_0=1$.

## Depends on

- [Neumann wavenumber on an interval](../../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/neumann-wavenumber.md)
- [Sealed-end cosine mode of a cable](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/cos-mode.md)

## Proof depends on

- [Neumann eigenvalues and eigenfunctions on [0, π]](neumann-eigenvalues-pi.md)

## Expansion

Prove the eigenvalues on $[0,L]$ by rescaling $t\mapsto\pi t/L$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.6.3, pp. 238–239, the only eigenvalues $\lambda_n=n^2\pi^2/L^2$ for integers $n\geq0$ with eigenfunctions $\cos(n\pi x/L)$, including the constant eigenfunction, and the picked solutions $X_n(x)=\cos(n\pi x/L)$ and $X_0(x)=1$.

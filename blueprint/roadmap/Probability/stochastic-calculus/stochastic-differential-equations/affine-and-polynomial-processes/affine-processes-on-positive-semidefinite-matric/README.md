# Affine processes on positive semidefinite matrices

A stochastically continuous time-homogeneous Markov process on the cone $S_d^+$ of positive semidefinite $d \times d$ matrices,
possibly killed, is affine if its Laplace transform is exponential-affine in the initial state:
$\int e^{-\langle u, \xi\rangle}p_t(x, d\xi)$ $= e^{-\phi(t, u) - \langle\psi(t, u), x\rangle}$ for all $t \ge 0$ and $u, x \in S_d^+$, with
$\langle x, y\rangle = \mathrm{Tr}(xy)$. The card also defines the admissible parameter sets of Cuchiero, Filipović, Mayerhofer and Teichmann.

## Idea

Matrix-valued affine processes model stochastic covariance. Because the state is positive semidefinite, the Laplace transform is used
instead of the characteristic function. In an admissible parameter set the constant drift must dominate $(d - 1)$ times the linear
diffusion coefficient, and the linear drift and jump coefficients satisfy inequalities at boundary points of the cone, where
$\langle x, u\rangle = 0$.

## Statements

- [Affine process on positive semidefinite matrices](affine-process-on-positive-semidefinite-matrices.md)
- [Admissible parameter set for affine processes on positive semidefinite matrices](admissible-parameter-set-on-positive-semidefinite-matrices.md)

## Sources

- C. Cuchiero, D. Filipović, E. Mayerhofer and J. Teichmann, "Affine processes on positive semidefinite matrices", *The Annals of Applied Probability* 21(2):397–463, 2011, <https://doi.org/10.1214/10-aap710>, Section 2 (Definitions 2.1–2.3).

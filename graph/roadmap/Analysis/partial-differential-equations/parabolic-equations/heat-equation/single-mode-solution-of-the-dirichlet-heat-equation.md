# Single-mode solution of the Dirichlet heat equation

On the nondimensional interval $[0, 1]$ with any real diffusivity $\kappa$ (Lebl assumes $\kappa > 0$; the identity for arbitrary real $\kappa$ is derived here), the function $u(t, x) = e^{-\kappa\pi^2 t}\sin(\pi x)$, $t \ge 0$,
satisfies $u_t = \kappa\,u_{xx}$, the boundary conditions $u(t, 0) = u(t, 1) = 0$ and the initial condition $u(0, x) = \sin(\pi x)$. On a
physical interval of length $\ell > 0$ the same mode is $e^{-\kappa\pi^2 t/\ell^2}\sin(\pi x/\ell)$. This is one exact solution, not a
well-posedness result for arbitrary initial data.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md)

## Sources

- J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, version 6.11, Section 4.6, separation of variables and the heat equation, <https://www.jirka.org/diffyqs/>.

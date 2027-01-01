# Green kernel of the regular Sturm–Liouville resolvent

Let $L$ be the regular separated Sturm–Liouville operator on $H_0=C([a,b],\mathbb C)$ with weight $r$. Let $u_a,u_b$ be the left and right normalized boundary solutions at $z\in\mathbb C$. Suppose the boundary Wronskian $W(z)$, taken in the order $u_b,u_a$, is nonzero. For $x,t\in[a,b]$ the Green kernel is

$$
G_z(x,t)=\frac{u_a(z,\min\{x,t\})\,u_b(z,\max\{x,t\})}{W(z)}.
$$

The map $R_z$ given by

$$
(R_zg)(x)=\int_a^b G_z(x,t)g(t)r(t)\,dt
$$

is the inverse of $L-zI:D(L)\to H_0$: it maps $H_0$ onto $D(L)$, with $(L-zI)R_zg=g$ for $g\in H_0$ and $R_z(L-zI)f=f$ for $f\in D(L)$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)

## Proof depends on

- [Variation of constants for time-varying linear systems](../../../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Lagrange identity at the endpoints](../boundary-data-for-sturm-liouville-operators/lagrange-identity-at-the-endpoints.md) with the [endpoint Wronskians](../boundary-data-for-sturm-liouville-operators/endpoint-wronskians-on-the-maximal-domain.md) in the regular case (Teschl, §5.4, (5.56)–(5.57) and (5.69), pp. 157, 159).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, (5.59)–(5.65), pp. 157–158, and (5.67)–(5.69), p. 159.

## Related topics

- [Green's kernel of the Dirichlet Laplacian on $(0, 1)$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md)
- [Derivative jump of the Green kernel at the diagonal](../two-solution-green-kernels-on-the-line/deriv-within-kernel-jump.md)

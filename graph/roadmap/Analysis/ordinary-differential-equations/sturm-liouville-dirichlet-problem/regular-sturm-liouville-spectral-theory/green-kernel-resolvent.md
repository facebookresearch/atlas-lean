# Green kernel of the regular Sturm–Liouville resolvent

Let $L$ be the regular separated Sturm–Liouville operator with weight $r$, and choose $z\in\mathbb C$ such that the boundary Wronskian $W(z)$ is nonzero. For $x,t\in[a,b]$ the Green kernel is

$$
G_z(x,t)=\frac{u_a(z,\min\{x,t\})\,u_b(z,\max\{x,t\})}{W(z)},
$$

where $u_a,u_b$ are the left and right normalized boundary solutions. The map $R_z$ given by

$$
(R_zg)(x)=\int_a^b G_z(x,t)g(t)r(t)\,dt
$$

is the inverse of $L-zI:D(L)\to H_0$: it maps $H_0$ onto $D(L)$, with $(L-zI)R_zg=g$ for $g\in H_0$ and $R_z(L-zI)f=f$ for $f\in D(L)$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)

## Proof depends on

- [Variation of constants for time-varying linear systems](../../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)

## Expansion

- Prove the Lagrange identity $\int_c^d g\,(Lf)\,r\,dx=W_c(g,f)-W_d(g,f)+\int_c^d(Lg)\,f\,r\,dx$ for $f,g\in C^2([a,b],\mathbb C)$ and $a\le c<d\le b$, where $W_x(g,f)=g(x)\,p(x)f'(x)-p(x)g'(x)\,f(x)$ (Teschl, 2012, §5.4, (5.56), pp. 156–157).
- Prove that $W_a(u_a(z),f)=-\mathrm{BC}_a(f)$ for $f\in C^2([a,b],\mathbb C)$ (used without proof in Teschl, 2012, §5.4, proof of (5.69), p. 159).
- Prove that $W_b(u_b(z),f)=-\mathrm{BC}_b(f)$ for $f\in C^2([a,b],\mathbb C)$ (used without proof in Teschl, 2012, §5.4, proof of (5.69), p. 159).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, (5.59)–(5.65), pp. 157–158, and (5.67)–(5.69), p. 159.

## Related topics

- [Green's kernel of the Dirichlet Laplacian on $(0, 1)$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md)
- [Derivative jump of the Green kernel at the diagonal](../two-solution-green-kernels-on-the-line/deriv-within-kernel-jump.md)

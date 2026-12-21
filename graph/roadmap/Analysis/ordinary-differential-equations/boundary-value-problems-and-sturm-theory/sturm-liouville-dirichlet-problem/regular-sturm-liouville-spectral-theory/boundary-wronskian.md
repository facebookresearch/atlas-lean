# Boundary Wronskian of a separated Sturm–Liouville problem

For the separated operator $L$ with boundary angles $\alpha,\beta$, let $u_a(z,\cdot)$ and $u_b(z,\cdot)$ solve the differential equation at $z$. Normalize the state $(u,pu')$ for $u_a$ to $(\sin\alpha,\cos\alpha)$ at $a$, and for $u_b$ to $(\sin\beta,\cos\beta)$ at $b$.

The boundary Wronskian $W(z)$ is the modified Wronskian of these solutions in the order $u_b,u_a$. Evaluated at the left endpoint, its defining expression is

$$
W(z)=p(a)\big(u_b(z,a)\,\partial_xu_a(z,a)-u_a(z,a)\,\partial_xu_b(z,a)\big).
$$

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md) — uniqueness for the initial data
- [Liouville's formula for the principal matrix solution](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md) — constancy of the determinant for the trace-zero system

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.3, (5.47)–(5.48), p. 154; §5.4, (5.61)–(5.62), pp. 157–158.

# A regular Sturm–Liouville operator is symmetric and has simple real eigenvalues

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with separated boundary conditions and weight $r$.

1. $\langle Lf,g\rangle_r=\langle f,Lg\rangle_r$ for all $f,g\in D(L)$.
2. Every eigenvalue of $L$ is real, and $\langle u,v\rangle_r=0$ if $u,v$ are eigenfunctions for different eigenvalues.
3. The eigenfunctions for one eigenvalue $E$ are exactly the nonzero complex multiples of a single real-valued function, the [normalized solution](boundary-wronskian.md) $u_a(E,\cdot)$ at the left endpoint. So each eigenspace has dimension one.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): uniqueness for given initial data

## Expansion

First check the three statements against the cited passages. The proof integrates by parts twice; the boundary terms vanish because the states of two functions of $D(L)$ at an endpoint are proportional.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.2, (5.36)–(5.38) and Theorem 5.4, p. 149, and §5.4, (5.56)–(5.58), p. 157, and the proof of Theorem 5.11, p. 160 (not read; unverified), for symmetry, real eigenvalues and simple eigenvalues, respectively.
- The proof given with this page is derived here.

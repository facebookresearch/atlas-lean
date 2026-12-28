# Eigenfunction series of functions in the Sturm–Liouville domain converge uniformly

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with separated boundary conditions and weight $r$. Let $u_0,u_1,\dots$ be eigenfunctions, $Lu_n=E_nu_n$, with $\langle u_m,u_n\rangle_r=1$ if $m=n$ and $0$ otherwise. Let $z$ be a real number that is not an eigenvalue, and let $G_z$ be the [Green kernel](green-kernel-resolvent.md).

1. For every $x\in[a,b]$,

    $$
    \sum_{n}\frac{|u_n(x)|^2}{(E_n-z)^2}\le\int_a^b|G_z(x,t)|^2\,r(t)\,dt .
    $$

2. For every $f\in D(L)$ the series $\sum_n|\langle u_n,f\rangle_r\,u_n(x)|$ converges uniformly for $x\in[a,b]$.

The eigenfunctions need not form a basis here, and nothing is claimed about the sum of the series $\sum_n\langle u_n,f\rangle_r\,u_n$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Eigenvalues as zeros of the boundary Wronskian](zeros-of-the-boundary-wronskian.md): the kernel is defined, as $z$ is not an eigenvalue

## Proof depends on

- [Compactness of the regular Sturm–Liouville resolvent](compactness-of-the-resolvent.md): symmetry of the resolvent
- [A regular Sturm–Liouville operator is symmetric and has simple real eigenvalues](symmetry-and-simple-eigenvalues.md): the numbers $E_n$ are real
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

First check the statement against the cited proof. The proof uses Bessel's inequality for the functions $t\mapsto G_z(x,t)$.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, proof of Theorem 5.11, pp. 160–161 (not read; unverified), for the estimate of the Green kernel by Parseval's relation.
- The proof given with this page is derived here.

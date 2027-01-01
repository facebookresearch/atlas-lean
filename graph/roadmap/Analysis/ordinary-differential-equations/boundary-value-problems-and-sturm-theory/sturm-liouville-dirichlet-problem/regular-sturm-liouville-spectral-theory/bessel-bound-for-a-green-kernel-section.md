# Bessel bound for a Green kernel section

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with separated boundary conditions and weight $r$. Let $u_0,u_1,\dots$ be eigenfunctions, $Lu_n=E_nu_n$, with $\langle u_m,u_n\rangle_r=1$ if $m=n$ and $0$ otherwise. Let $z$ be a real number that is not an eigenvalue, and let $G_z$ be the [Green kernel](green-kernel-resolvent.md).

For every $x\in[a,b]$,

$$
\sum_{n}\frac{|u_n(x)|^2}{(E_n-z)^2}\le\int_a^b|G_z(x,t)|^2\,r(t)\,dt .
$$

The orthonormal family need not be a basis.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Eigenvalues as zeros of the boundary Wronskian](zeros-of-the-boundary-wronskian.md): the kernel is defined, as $z$ is not an eigenvalue

## Proof depends on

- [A regular Sturm–Liouville operator is symmetric and has simple real eigenvalues](symmetry-and-simple-eigenvalues.md): the numbers $E_n$ are real
- [Bessel's inequality](../../../../hilbert-spaces/separable-hilbert-spaces/bessel-inequality.md)
- [Convergence criterion for monotone real sequences](../../../../sequences-and-series/limits-of-real-sequences/monotone-convergence.md)

## Expansion

Check the bound against the cited proof, distinguishing Bessel's inequality from equality for a basis. Apply the finite inequality to $t\mapsto\overline{G_z(x,t)}$ since the weighted inner product conjugates its first argument. Pass to increasing partial sums.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, proof of Theorem 5.11, pp. 160–161, for the estimate of the Green kernel by Parseval's relation.
- The inequality for an orthonormal family is derived here.

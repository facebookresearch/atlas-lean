# Eigenfunction series of functions in the Sturm–Liouville domain converge uniformly

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with separated boundary conditions and weight $r$. Let $u_0,u_1,\dots$ be eigenfunctions, $Lu_n=E_nu_n$, with $\langle u_m,u_n\rangle_r=1$ if $m=n$ and $0$ otherwise. Let $z$ be a real number that is not an eigenvalue, and let $G_z$ be the [Green kernel](green-kernel-resolvent.md).

For every $f\in D(L)$ the series $\sum_n|\langle u_n,f\rangle_r\,u_n(x)|$ converges uniformly for $x\in[a,b]$.

The eigenfunctions need not form a basis here, and nothing is claimed about the sum of the series $\sum_n\langle u_n,f\rangle_r\,u_n$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Eigenvalues as zeros of the boundary Wronskian](zeros-of-the-boundary-wronskian.md): the kernel is defined, as $z$ is not an eigenvalue
- [Uniform limits of continuous functions](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md): the uniform convergence convention.

## Proof depends on

- [Compactness of the regular Sturm–Liouville resolvent](compactness-of-the-resolvent.md): symmetry of the resolvent
- [A regular Sturm–Liouville operator is symmetric and has simple real eigenvalues](symmetry-and-simple-eigenvalues.md): the numbers $E_n$ are real
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Bessel bound for a Green kernel section](bessel-bound-for-a-green-kernel-section.md)
- [Bessel's inequality](../../../../hilbert-spaces/separable-hilbert-spaces/bessel-inequality.md)
- [Convergence criterion for monotone real sequences](../../../../sequences-and-series/limits-of-real-sequences/monotone-convergence.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Uniform convergence to a pointwise limit of a uniformly Cauchy family](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/pointwise-to-uniform.md)

## Expansion

Check the uniform convergence step against the cited proof. Put $g=(L-zI)f$ and use resolvent symmetry to express the coefficients of $f$ in terms of those of $g$. Apply Cauchy–Schwarz to a finite tail and bound the Green kernel on the compact square. Do not assume completeness of the eigenfunctions.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, proof of Theorem 5.11, pp. 160–161 (not read; unverified), for the estimate of the Green kernel by Parseval's relation.
- The proof given with this page is derived here.

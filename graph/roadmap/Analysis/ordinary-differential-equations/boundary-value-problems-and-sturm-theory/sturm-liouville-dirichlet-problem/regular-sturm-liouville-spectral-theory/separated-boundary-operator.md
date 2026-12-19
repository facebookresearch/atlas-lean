# Regular Sturm–Liouville operator with separated boundary conditions

Fix the coefficients of a regular Sturm–Liouville equation on $[a,b]$ and two real angles $\alpha,\beta$. The underlying space $H_0=C([a,b],\mathbb C)$ has inner product and norm

$$
\langle f,g\rangle_r=\int_a^b \overline{f(x)}\,g(x)r(x)\,dx,
\qquad \|f\|_r=\sqrt{\langle f,f\rangle_r}.
$$

The operator $L$ sends $f$ to $(qf-(pf')')/r$. Its domain $D(L)$ consists of the functions $f\in C^2([a,b],\mathbb C)$ subject to the two conditions

$$
 f(a)\cos\alpha=p(a)f'(a)\sin\alpha,\qquad
 f(b)\cos\beta=p(b)f'(b)\sin\beta.
$$

An eigenfunction at $z$ is a nonzero member $u$ of this domain with $Lu=zu$; the eigenvalues are the $z$ for which such a $u$ exists.

## Depends on

- [Regular Sturm–Liouville equation](regular-equation.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) — the norm induced by an inner product

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.1, (5.16)–(5.17), p. 144; §5.2, (5.37)–(5.38), p. 149; §5.3, (5.45), p. 153; §5.2, (5.20), p. 146 (induced norm); §5.4, (5.52)–(5.55), pp. 155–156.

## Related topics

- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) — the endomorphism version of the eigenvalue definition
- [Existence for the Sturm–Liouville Dirichlet problem on the closed unit interval](../sturm-liouville-existence.md)
- [Uniqueness for the Sturm–Liouville Dirichlet problem on the closed unit interval](../sturm-liouville-uniqueness.md)

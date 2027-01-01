# Transform of a Green row and its quasi-derivative

Use the separated scalar realization with regular left endpoint, boundary-normalized basis $s,c$, right solution $u_b$ and transform $U$. For $z\in\rho(A)$ the canonical resolvent kernel is $G(z,x,y)=s(z,\min(x,y))u_b(z,\max(x,y))$. At every fixed interior $x$ its row and its first-coordinate quasi-derivative have transforms

$$U[G(z,x,\cdot)](\lambda)=\frac{s(\lambda,x)}{\lambda-z},\qquad U[p(x)\partial_xG(z,x,\cdot)](\lambda)=\frac{s^{[1]}(\lambda,x)}{\lambda-z}.$$

The two equalities are in $L^2(\mathbb R,d\mu)$. The derivative in the second input is the piecewise quasi-derivative in the first coordinate: it is $s^{[1]}(z,x)u_b(z,y)$ for $y>x$, and $u_b^{[1]}(z,x)s(z,y)$ for $y<x$. Its value at the singleton $y=x$ does not affect its spatial $L^2$ class.

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../unbounded-self-adjoint-and-trace-class-operators.md): in the unitary representation the resolvent acts by the bounded spectral function $1/(\lambda-z)$.
- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the localized row pairing is continuous on square-integrable test data.
- [Green-row pairing for compact spectral data](green-row-pairing-for-compact-spectral-data.md): identifies the row’s spectral pairing at each interior point and explains how compact tests determine its transform.
- [Quasi-derivative of the compact spectral Green-row pairing](quasi-derivative-of-the-compact-spectral-green-row-pairing.md): differentiates the pairing, with cancellation of the moving-limit terms on the spatial side.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=248), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Lemma 9.15, (9.57)–(9.59), p. 236, with (9.45)–(9.47), p. 234; §9.2, Lemma 9.7, (9.27)–(9.28), pp. 224–225.

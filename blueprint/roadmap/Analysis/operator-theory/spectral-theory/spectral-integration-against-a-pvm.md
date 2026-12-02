# Spectral integration against a projection-valued measure

Let $P$ be a projection-valued measure on $(X,\Sigma)$ acting on a complex Hilbert space $H$. For a bounded measurable function $g:X\to\mathbb C$, define the bounded operator $g(P)$ by

$$\langle x,g(P)y\rangle=\int_Xg\,d\mu_{x,y}\quad(x,y\in H).$$

The bounded sesquilinear form and Hilbert-space Riesz representation determine this operator uniquely. The resulting map on bounded measurable functions is unital, complex-linear, multiplicative, and sends complex conjugation to the adjoint.

For a measurable real-valued function $g$, put

$$D_g=\{y\in H:\int_X|g|^2\,d\mu_y<\infty\}.$$

Let $g_n=g\,1_{\{|g|\le n\}}$. On $D_g$ define $g(P)y$ as the norm limit of $g_n(P)y$. The square-integrability condition makes these approximants Cauchy. This is the maximal spectral-integral domain. No separability or boundedness of $g$ is imposed in this second construction.

## Depends on

- [Projection-valued measures](projection-valued-measures.md)
- [Hilbert-space Riesz representation](../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [Cauchy–Schwarz](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Bounded Hilbert adjoints](../bounded-operators/hilbert-adjoint-operator.md)

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics 99, AMS, 2009, §§2.2 and 3.1, Theorem 3.1 (spectral integration).
- C. Remling, *Functional Analysis* lecture notes, Chapter 10, Theorem 10.3 (the bounded integral as a star homomorphism) and identity (10.3), $\|\Psi(f)x\|^2=\int|f|^2\,d\mu_{x,x}$ (the square-integrability norm identity used for the unbounded integral).

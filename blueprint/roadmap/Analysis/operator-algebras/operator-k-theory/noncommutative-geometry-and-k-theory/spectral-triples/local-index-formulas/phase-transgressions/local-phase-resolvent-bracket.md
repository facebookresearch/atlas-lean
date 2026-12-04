# The locally evaluated phase resolvent bracket

For the even phase word classes above, with p+1=N or N+1, define initially in a right half-plane and on the controlled neighborhood of $z_n=-n/2$

$$\mathscr B_t^z(X_0,\ldots,X_p)=\frac{(-1)^p\Gamma_E(z)}{2\pi i}\int_C\lambda^{-z}\operatorname{Tr}(\Gamma X_0R_t(\lambda)\cdots X_pR_t(\lambda))d\lambda.$$

C is the downward vertical contour fixed left of all phase Laplacian spectra, and the power uses the principal logarithm off the nonpositive real axis. At z_n take the holomorphic continuation. This is a local trace bracket for these controlled words, with no assertion of global meromorphic continuation or a finite-dimensional residue datum at t=1.

## Construction

The uniform word estimate supplies absolute trace convergence around z_n away from the separate gamma pole. For the exceptional point use the polynomial contour-zero argument and simple-gamma cancellation, justified by the cutoff convergence. These specify the local continuation uniquely. The same trace estimates persist farther to the right, connecting this local continuation with the initial integral.

## Depends on

- [Uniform trace bounds for even phase words](uniform-even-phase-trace-words.md)
- [Cancellation of a simple Euler-gamma pole](gamma-pole-cancellation.md)
- [The spectral phase operator family](../phase-calculus/phase-dirac-operator-family.md)

## Proof depends on

- [Trace-norm convergence of internal spectral cutoffs](spectral-cutoff-product-trace-convergence.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition4.12 contour/sign normalization, p.95; phase use of the same integrals and Remark7.2/Lemma7.10, pp.110,114–115.

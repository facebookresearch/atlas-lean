# Cook’s criterion on a time ray

**Lemma (Teschl, Lemma 12.3, (12.11)).** Let $H_0$ and $H$ be self-adjoint operators on a complex Hilbert space $\mathcal H$, with $D(H_0)\subseteq D(H)$. Fix a sign $\sigma\in\{-1,1\}$ and a vector $\psi\in D(H_0)$. If

$$\int_0^\infty \|(H-H_0)e^{-i\sigma sH_0}\psi\|_{\mathcal H}\,ds<\infty,$$

then $e^{i\sigma sH}e^{-i\sigma sH_0}\psi$ has a limit in $\mathcal H$ norm as $s\to+\infty$. The signs $\sigma=1$ and $\sigma=-1$ give the forward and backward time rays, respectively.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The unitary exponential of a self-adjoint operator](../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=297), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.1, Lemma 12.3, (12.11), p. 285; the proof uses the finite-time integral identity (12.13) on the same page.

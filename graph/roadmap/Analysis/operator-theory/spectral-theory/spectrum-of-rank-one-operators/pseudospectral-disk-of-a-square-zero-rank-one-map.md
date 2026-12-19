# The pseudospectral disk of a square-zero rank-one operator

Let $T$ be a bounded rank-one operator on a separable complex Hilbert space, with $T^2=0$. Write $a=\|T\|>0$. Its spectrum is $\{0\}$, and for $z\ne0$ the exact resolvent norm is

$$
\|(T-zI)^{-1}\|=\frac{2}{\sqrt{a^2+4|z|^2}-a}.
$$

Consequently, for every $\varepsilon>0$ its **closed** $\varepsilon$-pseudospectrum is the disk

$$
\{z\in\mathbb C: |z|\le\sqrt{\varepsilon(a+\varepsilon)}\}.
$$

The disk includes its boundary; its radius is asymptotic to $\sqrt{a\varepsilon}$ as $\varepsilon\downarrow0$.

## Depends on

- [Pseudospectrum](../../../numerical-analysis/stability-of-finite-difference-schemes/pseudospectrum.md)
- [Spectrum of $x \mapsto f(x)\,y$ when $f(y) = 0$](spectrum-smul-right-of-apply-eq-zero.md)

## Proof depends on

- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md)
- [The spectral norm is the largest singular value](../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), (2.69)–(2.71), printed p. 83: the resolvent convention. The main result is derived here.

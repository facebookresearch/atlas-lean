# Atom weight of a boundary-normalized eigenfunction

On $I=(a,b)$ let $\tau f=r^{-1}(-(pf')'+qf)$, with real $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Let $A$ be a self-adjoint realization in $L^2(I,r\,dx)$ with separated endpoint conditions (a boundary condition at each limit-circle end, none at a limit-point end). Suppose $a$ is regular: $a$ is finite and $p^{-1},q,r$ are integrable up to $a$. Choose $\alpha$ to describe the left boundary condition of $A$, namely $\cos\alpha\,h(a)-\sin\alpha\,(ph')(a)=0$, using the regular endpoint traces. Let $s(\lambda,\cdot)$ solve $\tau s=\lambda s$ with $s(\lambda,a)=\sin\alpha$ and $(ps')(\lambda,a)=\cos\alpha$. Use the scalar spectral measure $\mu$ for which the forward kernel is this very $s$, without a further factor. At each eigenvalue $E$ of $A$ its atom is

$$\mu(\{E\})=\left(\int_a^b |s(E,x)|^2r(x)\,dx\right)^{-1}.$$

These weights describe the pure point part of the measure; the entire measure is given by them only in the pure point case.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)

## Proof depends on

- [Forward kernels for a scalar spectral transform](forward-kernels-for-a-scalar-spectral-transform.md)
- [Multiplicity bound from independent interval solutions](multiplicity-bound-from-independent-interval-solutions.md): a regular left endpoint is limit circle, giving one ordered channel.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): For an eigenvalue $E$, the spectral projection of $\{E\}$ fixes $s(E)$, so its spectral transform is supported at $E$. Its value there is $\|s(E)\|^2$, since $s(E,\cdot)$ is real in the chosen normalization; unitarity gives the mass in (9.49).

## Expansion

Attach the boundary normalization and measure rescaling in (9.45)–(9.47), p. 234: if the original forward kernel is $\gamma(\lambda)s(\lambda,x)$, the scalar measure for $s$ is $|\gamma|^2$ times the original one.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=247), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, separated regular boundary condition and normalization (9.44)–(9.47), p. 234, worked example (9.48)–(9.50), pp. 234–235; §9.1, regular endpoint definition, p. 218.

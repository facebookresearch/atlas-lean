# Radial Bessel kernel of a free spectral cutoff

Let $H_0=-\Delta$ on $H^2(\mathbb R^n)\subset L^2(\mathbb R^n)$, $n\ge1$. For a real energy cutoff $\lambda$ let $P_\lambda=\mathbf1_{[0,\lambda)}(H_0)$, with $P_\lambda=0$ for $\lambda\le0$. For $\lambda>0$ the kernel giving this spectral projection by convolution is radial and, at distance $r>0$, equals

$$K_\lambda(r)=\left(\frac{\sqrt\lambda}{2\pi r}\right)^{n/2}J_{n/2}(r\sqrt\lambda).$$

Here $J_\nu$ is the Bessel function of the first kind. Thus $P_\lambda\psi$ has representative $x\mapsto\int_{\mathbb R^n}K_\lambda(|x-y|)\psi(y)\,dy$ for $\psi\in L^2(\mathbb R^n)$. The displayed radial formula need not assign a value at $r=0$.

## Depends on

- [Self-adjointness of the free Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [Bessel function of the first kind](../bessel-j.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order and exponent two in the stated dimension, componentwise for complex functions.
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Hankel kernel for functions of the free Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/hankel-kernel-for-functions-of-the-free-laplacian.md): evaluate the radial kernel for $f=\mathbf 1_{[0,\lambda)}$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the indicator in the self-adjoint functional calculus gives a bounded orthogonal projection on the full Hilbert space.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the radial kernel from the weighted-square-integrable transform has square-integrable translates; pair a translate with the input to get the convolution representative.
- [Order-raising integral for the Bessel function of the first kind](order-raising-integral-for-the-bessel-function-of-the-first-kind.md): substitute $t=rs$, where $s$ is the radial momentum, to evaluate the cutoff integral at Bessel order $\nu=n/2-1$.

## Expansion


The order-raising Bessel integral evaluates the cutoff in the Hankel formula. The general Hankel-kernel representation and the weighted $L^2$ integrability of its kernel remain to be expanded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.5, example after Theorem 7.22, (7.63)–(7.64), p. 204; weighted radial transform and kernel norm (7.60)–(7.62), p. 203; §7.3, free Fourier realization (7.28)–(7.32), pp. 197–198.

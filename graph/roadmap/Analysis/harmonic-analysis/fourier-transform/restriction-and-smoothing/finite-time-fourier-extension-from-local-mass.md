# Local interval mass controls finite-window Fourier extension

Let $\mu$ be a locally finite positive Borel measure on $\mathbb R$. For $T>0$, define the Fourier extension $E_T f(t)=\int e^{-itx}f(x)\,d\mu(x)$, initially for compactly supported $L^2(\mu)$ functions. The target space is $L^2([-T,T],dt/(2T))$. Set

$$
 M_T=\sup_{a\in\mathbb R}\mu([a,a+1/T]).
$$

The map extends boundedly on all of $L^2(\mu)$ exactly when $M_T<\infty$. Its squared norm satisfies

$$
 \cos^2(1/2)M_T\ \le\ \|E_T\|^2\ \le\ 12M_T.
$$

If $\mu$ is finite, its large-window limit is exact:

$$
 \lim_{T\to\infty}\|E_T\|^2=\sup_{x\in\mathbb R}\mu(\{x\}).
$$

In fact the Gram operators $E_T^*E_T$ converge in Hilbert–Schmidt norm to multiplication by $x\mapsto\mu(\{x\})$. The large-window statement concerns a supremum over input functions, not the Fourier mean of just the single measure $\mu$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Operators determined by square-integrable kernels](../../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)

## Proof depends on

- The Fourier integral of the tent of half-width $a>0$ (Lean, `MetaMathlibExt.Tent.kernel_eq` and `MetaMathlibExt.Tent.kernel_zero`), with $a=2T$ and $z=-iu$, for the positive weight that dominates the window.
- [For a locally finite measure on the line, the squared sinc kernel at scale $T$ has row integrals at most six times the largest mass of an interval of length $1/T$](squared-sinc-row-bound-from-local-interval-mass.md), for the row bound.
- [Schur test](../../../../MeasureTheory/integration/lintegral-lintegral-mul-sq-le-of-kernel.md), applied to $|f|$, for the integral operator with kernel $\sin^2(T(x-y))/(T(x-y))^2$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for bounding the complex quadratic form.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md) and [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for expanding the weighted time integral.
- [Bounded extension from a dense subspace](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md), for the bounded extension to all of $L^2(\mu)$ with the same norm.
- [For a finite measure on the line, the Gram operator of the Fourier extension averaged over $[-T,T]$ is the integral operator with the sinc kernel $\sin(T(x-y))/(T(x-y))$](gram-operator-of-a-finite-window-fourier-extension.md), for the Gram operator of a finite measure.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the $L^2(\mu\otimes\mu)$ convergence of the Gram kernels.
- [Norm of a multiplication operator on L²](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm.md), for the norm of multiplication by $x\mapsto\mu(\{x\})$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, Theorem 5.5, (5.13)–(5.14), printed pp. 150–151, for the Fourier convention and for the time average of the Fourier transform of a single measure, the Fourier mean that the last sentence of the statement contrasts with. The main result is derived here.

## Expansion

- Settle the two lemma pages linked under `## Proof depends on`, then formalize the statement.

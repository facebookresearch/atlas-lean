# Two heat increments detect a critical spectral tail

Let $A\ge0$ be a possibly unbounded self-adjoint operator on a complex Hilbert space and let $f$ be any vector. Its finite positive spectral measure is $\mu(B)=\|E_A(B)f\|^2$. For $t>0$ write $d_t=(I-e^{-tA})f$ and define two real, nonnegative measurements

$$D_1(t)=\|d_t\|^2,\qquad D_2(t)=\langle d_t,d_{2t}\rangle.$$

Both $D_1(t)/t$ and $D_2(t)/t$ have finite limits as $t\downarrow0$ **if and only if** $x\mu((x,\infty))$ has a finite limit $L$ as $x\to\infty$. The ratios $D_1(t)/t$ and $D_2(t)/t$ then have the respective limits

$$2L\log2,\qquad L(3\log3-2\log2).$$

This includes $L=0$ and requires neither a density nor any domain assumption on $f$. The first finite limit alone does **not** imply a tail limit, even for a nonnegative diagonal operator.

More precisely, set $\nu_x(B)=x\mu(xB)$ for Borel $B\subset(0,\infty)$. A limiting measure here is a subsequential vague limit of $\nu_x$ as $x\to\infty$, meaning convergence on continuous tests of compact support in $(0,\infty)$. For each $a\ge0$, the single-increment condition $D_1(t)/t\to a$ is equivalent to these two requirements:

1. $\sup_{x>0}x\mu((x,\infty))<\infty$;
2. every limiting measure $\nu$ satisfies $\nu(2B)=\nu(B)/2$ for all Borel $B\subset(0,\infty)$ and $2\int_{[1,2)} y\,d\nu(y)=a$.

Every nonnegative (possibly zero) measure on $(0,\infty)$ that scales dyadically as in item 2 and has that finite octave integral can occur as a limiting measure of a finite spectral measure having the stated slope. The mixed measurement forces the stronger conclusion $d\nu=L y^{-2}dy$ for every limiting measure.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Helly's selection theorem](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](uniqueness-of-laplace-transforms-for-finite-nonn.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

A good expansion links:

- a page writing $D_1(t)$ and $D_2(t)$ as integrals of explicit kernels in $t\lambda$ against the spectral measure $\mu$, through the [measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md) (Teschl, §3.1, Theorem 3.2, (3.30)–(3.33), for the spectral measure and the calculus);
- a page defining vague convergence of measures on $(0,\infty)$ and the rescaled measures $\nu_x$, with vague limits obtained from [Helly's selection theorem](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md);
- a page on measures with the tail bound $\eta((u,\infty))\le C/u$: the layer-cake formula and passage to vague limits for continuous test functions bounded by a multiple of $\min(1,y^2)$, using [dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) and [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md);
- a page showing that a limiting measure with linear first-increment integral scales dyadically, with the octave identity, using [uniqueness of Laplace transforms at the nonnegative integers](uniqueness-of-laplace-transforms-for-finite-nonn.md);
- a page showing that linear first and second increment integrals force a limiting measure $L'y^{-2}dy$, by density of $\{m\log2+n\log3\}$ in $\mathbb R$;
- a page for the single-increment characterization (tail bound and dyadic limiting measures);
- a page for the two-increment criterion and the two limits $2L\log2$ and $L(3\log3-2\log2)$;
- a page realizing every dyadically scaling measure with finite octave integral as a limiting measure, in the multiplication model;
- a page for the diagonal example $Ae_j=2^je_j$ with a first slope but no tail limit.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), §3.1, Theorem 3.2, (3.30)–(3.33), printed pp. 104–105, for the setting: the spectral measure of a vector and the Borel functional calculus of a self-adjoint operator.

The main result is derived here.

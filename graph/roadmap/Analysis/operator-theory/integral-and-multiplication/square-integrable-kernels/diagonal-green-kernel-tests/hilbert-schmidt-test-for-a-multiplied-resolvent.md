# Hilbert–Schmidt test for a multiplied resolvent

Let $A$ be the separated self-adjoint Sturm–Liouville realization with canonical Green kernel $G$. Let $k\in L^2_{\mathrm{loc}}((a,b),r\,dx)$ and let $M_k$ denote multiplication by $k$, on its maximal domain of vectors whose product with $k$ lies in the weighted $L^2$ space. The product has domain $\{f\in H:R_A(z)f\in D(M_k)\}$, where $H=L^2((a,b),r\,dx)$. For $z\notin\mathbb R$, $M_k R_A(z)$ is Hilbert–Schmidt if and only if

$$\int_a^b |k(x)|^2\frac{\operatorname{Im}G(z,x,x)}{\operatorname{Im}z}r(x)\,dx<\infty.$$

When finite, the integral equals $\|M_kR_A(z)\|_{\rm HS}^2$ and the product is defined on all of $H$. The multiplier acts on the output coordinate $x$.

## Depends on

- [Canonical Green kernel from endpoint solutions](canonical-green-kernel-from-endpoint-solutions.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Operators determined by square-integrable kernels](../operators-and-kernel-norms.md): For a product-square-integrable kernel this gives the forward construction and the norm isometry.

## Proof depends on

- [Imaginary diagonal as a weighted row norm](imaginary-diagonal-as-a-weighted-row-norm.md): apply the row norm identity after multiplying the row at $x$ by $k(x)$.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): the squared modulus of the weighted kernel is nonnegative, whether the double integral is finite or infinite.
- [Hilbert–Schmidt kernel criterion on a separable $L^2$ space](../hilbert-schmidt-kernel-criterion.md): existence of a square-integrable kernel and the formula for the squared norm.
- [Kernel of a multiplied Green resolvent](kernel-of-a-multiplied-green-resolvent.md): identification with $k(x)G(z,x,y)$ on the weighted square and the full product domain in the finite case.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, Lemma 9.12, (9.35)–(9.36), p. 229; §6.3, kernel and squared Hilbert–Schmidt norm (6.11), (6.16), pp. 163–164; §2.2, multiplication domain (2.15), p. 66.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=176), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §6.3, Lemma 6.10, (6.16)–(6.17), p. 164, for the converse kernel criterion; §9.2, Lemma 9.7, (9.27)–(9.28), p. 224, for the resolvent integral used in the norm computation in Lemma 9.12, p. 229.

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

## Expansion

Attach the Hilbert–Schmidt kernel criterion and squared norm of §6.3, Lemma 6.10, pp. 163–164, including identification of the kernel with the natural product for a locally square-integrable multiplier in Lemma 9.12, p. 229.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, Lemma 9.12, (9.35)–(9.36), p. 229; §6.3, kernel and squared Hilbert–Schmidt norm (6.11), (6.16), pp. 163–164; §2.2, multiplication domain (2.15), p. 66.

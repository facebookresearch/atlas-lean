# Weak decay of absolutely continuous spectral orbits

**Lemma (Teschl, §5.2, pp. 150–151).** Let $A$ be self-adjoint on a separable complex Hilbert space $H$, with spectral measure $E$. Suppose $v\in H$ has absolutely continuous scalar spectral measure: the measure $B\mapsto\|E(B)v\|^2$ on Borel subsets $B$ of $\mathbb R$ is absolutely continuous with respect to Lebesgue measure. Then the unitary orbit $e^{-itA}v$, with $t\in\mathbb R$, converges weakly to zero as $|t|\to\infty$.

## Proof

Write $m$ for Lebesgue measure on $\mathbb R$. For each $h\in H$, let $\mu_{h,v}$ be the finite complex coefficient measure defined by $\mu_{h,v}(B)=\langle h,E(B)v\rangle$ for Borel subsets $B\subseteq\mathbb R$, with the inner product linear in its second argument. If $m(B)=0$, then for every Borel subset $C\subseteq B$ we also have $m(C)=0$. By the hypothesis on $v$, $\|E(C)v\|^2=0$, so $E(C)v=0$ and $\mu_{h,v}(C)=0$. Thus the finite signed measures $\operatorname{Re}\mu_{h,v}$ and $\operatorname{Im}\mu_{h,v}$ are absolutely continuous with respect to $m$.

By the Radon–Nikodym theorem for finite signed measures, the real and imaginary parts have densities $f_1,f_2\in L^1(\mathbb R,m)$, respectively. Hence $d\mu_{h,v}=f_{h,v}\,dm$, where $f_{h,v}=f_1+if_2$ belongs to $L^1(\mathbb R,m)$ because $|f_{h,v}|\le |f_1|+|f_2|$. The spectral theorem gives

$$\langle h,e^{-itA}v\rangle=\int_{\mathbb R} e^{-it\lambda}\,d\mu_{h,v}(\lambda)=\int_{\mathbb R} e^{-it\lambda}f_{h,v}(\lambda)\,d\lambda.$$

The real-line Riemann–Lebesgue lemma makes the last integral tend to zero as $|t|\to\infty$. Since this holds for every $h\in H$, the orbit converges weakly to zero.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The unitary exponential of a self-adjoint operator](../../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Absolute continuity of a vector measure with respect to another](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Finite complex coefficient measure of a PVM](../../../spectral-theory/spectral-measures-and-integrals/scalar-measure/scalar-measure.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Radon–Nikodym theorem for finite signed measures](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)
- [The Radon–Nikodym derivative of a finite signed measure is integrable](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/integrable-rn-deriv.md)

## Expansion

Attach the real-line Riemann–Lebesgue lemma for Lebesgue-integrable densities, invoked in Teschl, §5.2, p. 151, with a reference to Lemma 7.7, p. 191.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.2, equation (5.12), p. 150, and the absolutely continuous coefficient-measure argument on p. 151, which invokes Lemma 7.7. The separability convention is stated in §1.2, p. 48.

# A square-integrable holomorphic function extends across the puncture

Write $D=\{z\in\mathbb C:|z|<1\}$ and $D^*=D\setminus\{0\}$. If $f:D^*\to\mathbb C$ is holomorphic and $\int_{D^*}|f|^2\,dA<\infty$ for Lebesgue area $dA$, then $f$ has a unique holomorphic extension to $D$. The extension has the same squared area norm, so restriction identifies $A^2(D)$ with $A^2(D^*)$. No pointwise bound at the puncture is assumed.

## Depends on

- [Bergman space $A^2$ of the unit disc](../../../analytic-function-spaces/bergman-space/bergman.md): on the unit disc $A^2$ consists of holomorphic functions with finite integral of their squared modulus against unweighted area.
- [The volume Bergman space of a domain in several variables](../../../analytic-function-spaces/bergman-kernels-on-complex-domains/square-integrable-holomorphic-functions.md): $A^2(D^*)$ is the case $n=1$, $U=D^*$.
- [Open unit disc](../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): only the center of the open unit disc is removed.
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): complex differentiability at every point of the open sets $D^*$ and $D$.

## Proof depends on

- [Harmonicity of the real and imaginary parts of a holomorphic function](../../../../potential-theory/harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md): for $0<|z|<1/2$ put $r=|z|/2$ and $E_z=\{w:|w-z|\le r\}$. This closed disc lies in $D^*$, where both parts of $f$ are harmonic.
- [Mean-value property of harmonic functions, and its converse](../../../../potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): applying the area mean to each part gives $f(z)=(\pi r^2)^{-1}\int_{E_z} f\,dA$.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): pair $f$ with the constant one in $L^2(E_z,dA)$. The norm of one is $\sqrt\pi r$, so $|z f(z)|\le (2/\sqrt\pi)\left(\int_{E_z}|f|^2\,dA\right)^{1/2}$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the integrals on the right tend to zero: along any $z\to0$ the integrands $\mathbf{1}_{E_z}|f|^2$ are dominated on $D^*$ by $|f|^2$ and tend pointwise to zero since $E_z\subseteq\{|w|\le3|z|/2\}$. In particular $z f(z)\to0$.
- [The divided differences of a holomorphic function are holomorphic](differentiable-on-iterate-dslope.md): set $h(z)=z^2 f(z)$ off zero and $h(0)=0$. Its difference quotient at zero is $zf(z)\to0$, so $h$ is holomorphic throughout $D$ with $h(0)=h^{\prime}(0)=0$. Its first divided difference at zero extends $zf(z)$ with value zero there; its second therefore extends $f$. Continuity gives uniqueness from agreement on $D^*$. Since the singleton has area zero, adding it does not change the norm.

## Related topics

- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](riemann-removable-singularity.md): boundedness near the missing point is a sufficient hypothesis for removability. Here the starting hypothesis is area integrability, not a supplied uniform bound.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=161), v4.5 (December 9, 2026), §5.2. The identification across a single puncture is posed as an exercise in Exercise 5.2.3(a), printed p. 161. The area mean and Cauchy–Schwarz estimate on an interior disc are the one-variable case of the proof of Lemma 5.2.1 on that page. The choice of shrinking discs and the two divisions above verify part (a).

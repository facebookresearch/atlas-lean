# Classical forced heat evolution for spatially regular forcing

Let $A:D(A)\subseteq H\to H$ be a nonpositive self-adjoint operator on a complex Hilbert space, with $S(t)=e^{tA}$ for $t\ge0$. Fix $T>0$ and $0<\alpha<1$. Assume $h:[0,T]\to H$ is norm-continuous and bounded as a function into $D_A(\alpha,\infty)$, the space with norm

$$\|v\|_{D_A(\alpha,\infty)}=\|v\|+\sup_{0<r\le1}r^{1-\alpha}\|AS(r)v\|.$$

For $x\in H$, the function

$$u(t)=S(t)x+\int_0^t S(t-s)h(s)\,ds$$

is the unique classical solution of $u'=Au+h$, $u(0)=x$: it is continuous into $H$ on $[0,T]$, continuously differentiable into $H$ on $(0,T]$, and continuous there into $D(A)$ with the graph norm $\|v\|+\|Av\|$. No derivative at zero is required.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Derivatives and integrals of power laws](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)

## Expansion

- Prove that $v(t)=\int_0^tS(t-s)h(s)\,ds$ is continuous into $D(A)$ with the graph norm and continuously differentiable into $H$ on $[0,T]$, with $v'=Av+h$ and $v(0)=0$ (Lorenzi–Lunardi–Metafune–Pallara, 2005, §4.1, Theorem 4.1.9, pp. 58–59).
- Prove that for $x\in H$ the map $t\mapsto S(t)x$ is continuously differentiable into $H$ on $(0,T]$, continuous there into $D(A)$ with the graph norm, and satisfies $\frac{d}{dt}S(t)x=AS(t)x$ (stated without proof in Lorenzi–Lunardi–Metafune–Pallara, 2005, §4.1, Corollary 4.1.10, p. 59).

## Sources

- Luca Lorenzi, Alessandra Lunardi, Giorgio Metafune and Diego Pallara, [*Analytic Semigroups and Reaction-Diffusion Problems*](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/I-Sem2005.pdf#page=59), Internet Seminar 2004–2005, 16 February 2005, §2.2, Proposition 2.2.1, pp. 28–29 (self-adjoint dissipative generators); §3.1, Definition 3.1.1, (3.2), p. 41; §4.1, Definition 4.1.1 and (4.4), pp. 51–52, Theorem 4.1.9 and Corollary 4.1.10(i), pp. 58–59; uniqueness in Remark 4.1.3, p. 52.

## Related topics

- [Duhamel's formula (variation of constants)](../../../../ordinary-differential-equations/duhamel-variation-of-constants.md): the bounded-generator formula, not the regularity result for this possibly unbounded generator.

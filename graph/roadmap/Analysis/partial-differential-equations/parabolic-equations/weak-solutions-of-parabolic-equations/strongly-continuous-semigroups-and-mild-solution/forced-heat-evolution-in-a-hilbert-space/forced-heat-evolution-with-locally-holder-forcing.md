# Classical forced heat evolution for Hölder continuous forcing

Let $A:D(A)\subseteq H\to H$ be a nonpositive self-adjoint operator on a complex Hilbert space, with $S(t)=e^{tA}$ for $t\ge0$. Fix $T>0$ and $0<\alpha<1$. Let $h:[0,T]\to H$ be $\alpha$-Hölder continuous. For every $x\in H$,

$$u(t)=S(t)x+\int_0^t S(t-s)h(s)\,ds$$

is the unique classical solution of $u'(t)=Au(t)+h(t)$ for $0<t\le T$, with $u(0)=x$. Here $u$ is continuous on $[0,T]$ in $H$, continuously differentiable on $(0,T]$ in $H$, and continuous on $(0,T]$ in the graph norm $\|v\|+\|Av\|$ of $D(A)$. The forcing is not required to take values in $D(A)$.

## Depends on

- [Hilbert space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectral integration against a projection-valued measure](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Hölder continuity on a set](../../../../singularity-formation-for-the-euler-equations/holder-on.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Action of the heat generator on the time integral with Hölder forcing](generator-of-the-heat-integral-with-holder-forcing.md)
- [Integral of a derivative on an ordered interval](../../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

- Prove that the mild solution $u$ of $u'=Au+h$ with $u(0)=x$ is a classical solution on $(0,T]$ as soon as $u$ is continuous on $(0,T]$ in the graph norm of $D(A)$ (Lorenzi–Lunardi–Metafune–Pallara, 2005, §4.1, Lemma 4.1.6, p. 54).
- Prove that $t\mapsto A\int_0^tS(t-s)h(s)\,ds$ is continuous on $(0,T]$ (Lorenzi–Lunardi–Metafune–Pallara, 2005, §4.1, proof of Theorem 4.1.7, pp. 55–57).

## Sources

- Luca Lorenzi, Alessandra Lunardi, Giorgio Metafune and Diego Pallara, [*Analytic Semigroups and Reaction-Diffusion Problems*](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/I-Sem2005.pdf#page=55), Internet Seminar 2004–2005, 16 February 2005, §2.2, Proposition 2.2.1, pp. 28–29; §4.1, Definition 4.1.1 and (4.4), pp. 51–52; Proposition 4.1.2 and Remark 4.1.3, p. 52; Theorem 4.1.7(i) and proof, pp. 55–57. The generator domain is dense in this Hilbert-space case.

## Related topics

- [Duhamel's formula (variation of constants)](../../../../../ordinary-differential-equations/duhamel-variation-of-constants.md): the bounded-generator formula, not the regularity result for this possibly unbounded generator.

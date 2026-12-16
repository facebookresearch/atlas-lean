# Action of the heat generator on the time integral with Hölder forcing

Let $A:D(A)\subseteq H\to H$ be a nonpositive self-adjoint operator on a complex Hilbert space, with $S(t)=e^{tA}$ for $t\ge0$. Fix $T>0$ and $0<\alpha<1$. Let $h:[0,T]\to H$ be $\alpha$-Hölder continuous. For $0<t\le T$ put $w(t)=\int_0^t S(t-s)h(s)\,ds$. Then $w(t)\in D(A)$ and

$$Aw(t)=\int_0^t AS(t-s)\big(h(s)-h(t)\big)\,ds+(S(t)-I)h(t).$$

The integral uses $s<t$; the formula does not apply $A$ to $h(t)$.

## Depends on

- [Hilbert space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectral integration against a projection-valued measure](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Hölder continuity on a set](../../../../singularity-formation-for-the-euler-equations/holder-on.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Closedness of a partial linear map](../../../../../operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Derivatives and integrals of power laws](../../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)
- [Norm of an integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Smoothing bound for the spectral heat semigroup](../smoothing-bound-for-the-spectral-heat-semigroup.md)
- [A closed operator commutes with integration of graph-continuous paths](integration-of-a-path-in-the-domain-of-a-closed-operator.md)
- [Heat evolution for a nonpositive self-adjoint operator](../spectral-heat-evolution.md)
- [Integral identities for a strongly continuous semigroup and its generator](../../../../../operator-theory/integral-identities-for-semigroup-generators.md)

## Sources

- Luca Lorenzi, Alessandra Lunardi, Giorgio Metafune and Diego Pallara, [*Analytic Semigroups and Reaction-Diffusion Problems*](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/I-Sem2005.pdf#page=56), Internet Seminar 2004–2005, 16 February 2005, §2.2, Proposition 2.2.1, pp. 28–29; §4.1, proof of Theorem 4.1.7, split (4.16) and domain and generator identities (4.17)(i)–(ii), pp. 55–56, with initial value zero; §1.3, Theorem 1.3.3(iii), p. 12, and Proposition 1.3.6(ii), p. 15.

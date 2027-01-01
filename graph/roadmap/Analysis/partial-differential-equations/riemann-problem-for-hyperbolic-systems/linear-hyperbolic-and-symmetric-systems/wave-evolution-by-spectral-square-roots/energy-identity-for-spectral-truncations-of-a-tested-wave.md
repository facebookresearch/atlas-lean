# For a tested solution of an abstract forced wave equation, each spectral truncation below a level $n$ has a continuously differentiable energy whose increase is the work of the truncated force

Let $A$ be a nonpositive self-adjoint operator on a complex Hilbert space $H$, with inner product linear in the second variable, let $B=(-A)^{1/2}$ be its nonnegative self-adjoint square root, and for $n\ge1$ let $P_n=\mathbf 1_{[0,n]}(B)$ be the spectral projection of $B$ for $[0,n]$. Take an open interval $I$, $s\in I$, a continuous $f:I\to H$, and $u\in C^1(I;H)$ solving $u''=Au+f$ in the tested sense: for every $h\in D(A)$, $\langle h,u(t)\rangle$ is twice differentiable with second derivative $\langle Ah,u(t)\rangle+\langle h,f(t)\rangle$.

**Lemma.** For each $n$, the truncation $u_n=P_nu$ lies in $C^2(I;H)$ and satisfies $u_n''=AP_nu+P_nf$ on $I$, where $AP_n$ and $BP_n$ are bounded. Its energy

$$
E_n(t)=\tfrac12\bigl(\|P_nu'(t)\|^2+\|BP_nu(t)\|^2\bigr)
$$

is continuously differentiable with $E_n'(t)=\operatorname{Re}\langle P_nu'(t),f(t)\rangle$, so that

$$
E_n(t)=E_n(s)+\int_s^t\operatorname{Re}\langle P_nu'(r),f(r)\rangle\,dr\qquad(t\in I).
$$

No condition on $u(s)$ is needed for the truncations.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md), for the self-adjoint operator $A$ and its domain.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md), for the square root $B$ and its spectral projections.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md), for $BP_n$ and $AP_n$ as the bounded functions $\lambda\mathbf 1_{[0,n]}(\lambda)$ and $-\lambda^2\mathbf 1_{[0,n]}(\lambda)$ of $B$.
- [Unital star homomorphism of bounded spectral integration](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integral-star-alg-hom.md), for products and adjoints of these bounded functions of $B$.
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md), for the intersection rule $P(S)P(T)=P(S\cap T)$, which carries the spectral measure of $P_nx$ by $[0,n]$ and puts $P_nH$ inside $D(B^2)$.
- [Scalar coefficient identity of the spectral integral](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md), for $\langle x,g(B)x\rangle=\int g\,d\mu_x$ with bounded $g$, which with $B\ge0$ gives zero spectral projection to every negative band.
- $B^2=-A$ with $D(B^2)=D(A)$, as $B$ is the square root of $-A$ (plain text).
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for integrating derivatives between two ordered times.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md), for integrals from $s$ to $t<s$ as negatives of ordered ones.
- [Continuous linear maps commute with interval integrals](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md), for moving the functionals $\langle h,\cdot\rangle$ through Hilbert-valued integrals.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for differentiating Hilbert-valued integrals with continuous integrands.
- [Strict derivative of the squared norm](../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md), for the derivative of $t\mapsto\|v(t)\|^2$.
- A bounded linear map composed with a differentiable Hilbert-valued curve is differentiable with the image derivative (plain text; Mathlib, `ContinuousLinearMap.hasFDerivAt` and `HasFDerivAt.comp_hasDerivAt`, over the real scalars), and two vectors with equal inner products against every vector are equal (plain text; Mathlib, `ext_inner_left`).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.

# Gaussian normalization for a complex matrix acting on real vectors

Let $A=B+iC$ be an $n\times n$ complex matrix, with entrywise real and imaginary parts $B$ and $C$. Assume $x^{\mathsf T}Bx>0$ for each nonzero real vector $x$, without imposing symmetry on $B$, and that

$$\|Cx\|_2<\|Bx\|_2\qquad\text{for every }x\in\mathbb R^n\setminus\{0\}.$$

For $v\in\mathbb C^n$, write $[v]^2=\sum_{j=1}^n v_j^2$, with no complex conjugation. Then, with ordinary Lebesgue measure on $\mathbb R^n$,

$$\int_{\mathbb R^n} \exp\!\bigl(-[Ax]^2\bigr)\,\det(A)\,dx=\pi^{n/2}.$$

The integral is absolutely convergent. Its factor is the complex determinant, not its absolute value; the norms in the hypothesis are real Euclidean norms.

## Depends on

- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md): the integration variable and the vectors compared in the strict inequality lie in real Euclidean space.
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): use the product of the ordinary one-dimensional Lebesgue measures, one for each real coordinate.

## Proof depends on

- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): the determinant is polynomial in the complex entries. For real $B$ with $x^{\mathsf T}Bx>0$ for every nonzero $x$, each $B_t=\tfrac12(B+B^{\mathsf T})+\tfrac t2(B-B^{\mathsf T})$, $0\le t\le1$, has the same positive quadratic form, so it is invertible; $\det B_0>0$ because $B_0$ is symmetric positive definite, so $\det B=\det B_1>0$ by continuity, and it agrees with the absolute Jacobian of the linear substitution.
- [Gaussian integral](../../elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): after the real change of variables each one-dimensional integral of $e^{-t^2}$ is $\sqrt\pi$.
- [Integral of a product of coordinate functions over Euclidean space](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/integral-prod-coord.md): multiply the one-dimensional Gaussian integrals to get the normalization at real matrices.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): the real unit sphere is compact.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): For $n=0$ the integral is $1$ by the empty determinant and unit mass of $\mathbb R^0$. For $n\ge1$ apply the extreme value theorem to the negative of $\|Bx\|^2-\|Cx\|^2$ on the unit sphere. The original difference has a strictly positive minimum there; by homogeneity this gives a Gaussian majorant. A positive margin persists on a small neighborhood of the parameter.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the entries enter the exponent quadratically in $x$. Locally the integrand and its first parameter derivatives are bounded by a constant times $(1+\|x\|^2)e^{-c\|x\|^2}$ for some $c>0$, which is dominated by a Gaussian with smaller exponent. This justifies holomorphic parameter dependence.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): the continuation from real parameters can be checked on the complex line $A(w)=B+wC$. The strict margin persists on a connected neighborhood of $[0,i]$: at $w=it$ the difference is $\|Bx\|^2-t^2\|Cx\|^2$ for $0\le t\le1$. For small real $w$, the real matrix $B+wC$ has positive determinant, so the change of variables gives the same integral. The identity theorem then gives its value at $w=i$.

## Related topics

- [The Gaussian integral of a positive definite form](../integral-exp-neg-two-pi-dot-product-mul.md): the existing real symmetric quadratic-form formula supplies a real-matrix comparison but has no off-diagonal complex phase.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=118), v4.5 (December 9, 2026), §3.3, the bilinear-square convention and Lemma 3.3.4 on printed p. 118; proof on pp. 118–119. The proof uses the real change of variables, Gaussian domination and continuation in the matrix entries. Some details of the parameter argument are posed as exercises in Exercises 3.3.2–3.3.4 on p. 119.
- Pinned Mathlib: [Jacobian of an invertible real linear change of variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L406-L411), [diagonal complex Gaussian integral with a linear term](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean#L276-L284), and [identity theorem at accumulation points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L233-L239).

# The shifted range of the half-line differentiator as the kernel of a functional

Let $H=L^2((0,\infty),dx;\mathbb C)$ and let $D$ be the closure in
$H$ of $D_0u=i u'$ with domain $C_c^\infty(0,\infty)$. For
$z=a+ib$ with $a,b\in\mathbb R$ and $b>0$, define the bounded complex
linear functional

$$
L_z(h)=\int_0^\infty e^{izx}h(x)\,dx.
$$

Then

$$
\operatorname{ran}(D-zI)=\ker L_z.
$$

In particular, for the inner product linear in its second argument,
the orthogonal complement of this range is the complex line spanned
by the unit vector $x\mapsto\sqrt{2b}\,e^{-i\overline z x}$.
The sign of $i$ in $D_0$ matters: this assertion uses the upper
half-plane.

## Depends on

- [Closable operator and its closure](../../symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md)
- [Symmetric operator](../../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Shifted norm identity for symmetric operators](../../spectral-theory/partial-hilbert-operators/cayley-isometries-and-defect-spaces/shifted-norm-identity-for-symmetric-operators.md), applied to $(D-aI)/b$.
- [Hölder's inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), for the product of the two absolute values.
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Expansion

For compactly supported smooth data in the kernel, construct a solution
with compact support away from zero. Approximate general kernel elements
by test functions with the same vanishing integral.

## Sources

The kernel description is derived here for the half-line example in the
shifted-range problem.

# Banach circle-path and circle-integral comparison

Let F be a complex Banach space, c in C, r>0, and f:C→F continuous on the circle of center c and radius r. For gamma(t)=c+r exp(2 pi i t), 0<=t<=1, its one-piece Bochner contour integral integral_0^1 gamma_prime(t)•f(gamma(t)) dt equals the circleIntegral of f on that circle, integral_0^(2pi) (i r exp(i theta))•f(c+r exp(i theta)) dtheta.

## Proof sketch

The globally smooth gamma has derivative 2 pi i r exp(2 pi i t). Let G(theta)=(i r exp(i theta))•f(c+r exp(i theta)). Then the first integrand is (2 pi)•G(2 pi t). The exact native affine interval scaling with positive slope2pi changes its integral to integral_0^(2pi) G(theta)dtheta, which is the fixed native circleIntegral definition. The finite one-form/function dictionary gives the same chosen one-piece contour representation. Continuity on the compact circle ensures genuine Bochner integrability in complete F. This is the explicit vector-valued deduction; the existing curveIntegral_circlePath theorem itself has scalar codomain C only.

## Depends on

- [A circle as a closed native path](native-circle-path.md)
- [Complex curves on a finite interval with finitely many C1 pieces](finite-piece-complex-curve.md)

## Proof depends on

- [Affine scaling of an oriented interval integral](../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/affine-scaling-of-an-interval-integral.md)
- [A complex vector function defines the corresponding real1-form integral](complex-function-one-form-integral-dictionary.md)

## Sources

- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean), actual generic normed complex-space circleIntegral definition, lines430–438.
- Atlas-Lean at verified public1abb6734598255679064c292ddbf4e62ae6571ae — [source edition](https://github.com/facebookresearch/atlas-lean/blob/1abb6734598255679064c292ddbf4e62ae6571ae/MathlibExt/Analysis/Complex/WindingNumber.lean), circlePath constructor and globally smooth circleMap rescaling, lines525–543; scalar-only curveIntegral_circlePath signature, lines549–551.

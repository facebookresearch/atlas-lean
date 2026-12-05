# Banach circle-path and circle-integral comparison

Let $F$ be a complex Banach space, $c\in\mathbb C$, $r>0$, and let $f:\mathbb C\to F$ be continuous on the circle with center $c$ and radius $r$. For $\gamma(t)=c+r e^{2\pi i t}$, $0\le t\le 1$, the following Bochner integrals agree:

$$
\int_0^1 \gamma\prime(t) f(\gamma(t))\,dt = \int_0^{2\pi} i r e^{i\theta} f(c+r e^{i\theta})\,d\theta.
$$

## Proof sketch

Set $G(\theta)=i r e^{i\theta} f(c+r e^{i\theta})$. Since $\gamma\prime(t)=2\pi i r e^{2\pi i t}$, the first integrand is $2\pi G(2\pi t)$. Both integrands are continuous on compact intervals. A tagged partition of $[0,1]$ scales to one of $[0,2\pi]$ with all interval lengths multiplied by $2\pi$, so the two Riemann sums agree and converge to the respective Bochner integrals. The finite one-form/function comparison gives the same one-piece contour integral.

## Depends on

- [A circle as a closed path](native-circle-path.md)
- [Complex curves on a finite interval with finitely many C1 pieces](finite-piece-complex-curve.md)

## Proof depends on

- [Affine scaling of an oriented interval integral](../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/affine-scaling-of-an-interval-integral.md)
- [A complex vector function defines the corresponding real 1-form integral](complex-function-one-form-integral-dictionary.md)

## Sources

- Roland Schnaubelt, *Spectral Theory*, Karlsruhe Institute of Technology, summer 2025 lecture notes, 30 July 2025 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/st-skript.pdf), §5.1, p. 109 (Banach-valued curve integral and its Riemann-sum construction).
- Gilbert Strang and Edwin Herman, *Calculus, Volume 1*, OpenStax, 2016, [§5.5, Substitution for Definite Integrals](https://openstax.org/books/calculus-volume-1/pages/5-5-substitution) (affine change of parameter; the same scaling of tagged sums applies in the Banach space).
- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean), circle integral in a normed complex space, lines 430–438.
- Atlas-Lean at revision 1abb6734598255679064c292ddbf4e62ae6571ae — [source edition](https://github.com/facebookresearch/atlas-lean/blob/1abb6734598255679064c292ddbf4e62ae6571ae/MathlibExt/Analysis/Complex/WindingNumber.lean), circlePath constructor and globally smooth circleMap rescaling, lines 525–543; scalar `curveIntegral_circlePath` comparison, lines 549–551.

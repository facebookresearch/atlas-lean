# Argument principle

The following three theorems use a common contour: a positively oriented, piecewise smooth simple closed path that contracts to a point in the region.

[Residue theorem for a simple closed curve](../residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md). If the function is holomorphic except at isolated singularities and none is on the path, only finitely many lie inside. Each contributes $2\pi i$ times its residue to the integral. At a singularity $a$ the residue is the coefficient of $(z-a)^{-1}$ in the Laurent expansion; see [Residue of a function at a point](../residue-theorem/residue.md) for the circle-integral definition.

[Argument principle for a simple closed curve](argument-principle.md). For a meromorphic $f$ with neither zeros nor poles on the path, the integral of $f'/f$ divided by $2\pi i$ gives the number of enclosed zeros minus the number of enclosed poles. Each zero counts with its multiplicity and each pole with its order. For the winding-number interpretation, see [Argument principle on a piecewise-smooth Jordan contour](argument-principle-on-a-piecewise-smooth-jordan-contour.md).
- [Divisors and boundary moduli on a circular annulus](divisors-and-boundary-moduli-on-a-circular-annulus.md)

[Rouché's theorem for a simple closed curve](../rouch-s-theorem/rouche.md). If $f$ and $g$ are holomorphic in the region and $|g|<|f|$ everywhere on the path, $f+g$ and $f$ have the same number of zeros inside, counting multiplicity.

## Logarithmic derivatives

- [Logarithmic derivative of a complex function](complex-logarithmic-derivative.md)
- [Logarithmic derivative of a product](logarithmic-derivative-of-a-product.md)

## Forms of the argument principle

- [The weighted argument principle on planar cycles](weights-and-signed-winding/README.md)
- [Argument principle on a closed disc](argument-principle-closed-ball-general.md)
- [Harmonic gradients from boundary directions](harmonic-gradients-from-boundary-directions.md)
- [Argument principle on a closed disc, with an integrability hypothesis](argument-principle-closed-ball.md)
- [Argument principle on a piecewise-smooth Jordan contour](argument-principle-on-a-piecewise-smooth-jordan-contour.md)
- [The argument principle with continuous boundary values](jordan-argument-principle.md)
- [Argument principle for a simple closed curve](argument-principle.md)
- [Square roots of meromorphic functions](square-roots-of-meromorphic-functions/README.md)
- [Recovering holomorphic zeros from log-modulus moments on two circles](holomorphic-zeros-from-two-circle-log-modulus-data.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6 (August 2025), §4.3, Definition 4.3.6, p. 70; §9.2, Definition 9.2.1 and Theorem 9.2.2, p. 144; §9.3, Definition 9.3.1 and Theorems 9.3.2–9.3.3, pp. 148–149.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=131), v1.10: §4.5, Proposition 4.5.6, p. 111, and §4.7, Theorem 4.7.3, p. 118 (homotopy invariance and the index of a simple closed contour); §5.2, Definition 5.2.8, p. 130 (meromorphic functions); §5.3, Definition 5.3.1 and Theorem 5.3.2, pp. 131–132 (Laurent coefficient, circle integral and residue theorem); §5.4, Theorem 5.4.1 and its discussion, pp. 136–137, and Corollary 5.4.3 and the classical inequality following it, p. 139 (zero and pole counts, winding number and Rouché's theorem). The contour used here is the positively oriented simple closed case of these cycle statements.
- [Only finitely many zeros and poles have nonzero cycle index](only-finitely-many-zeros-and-poles-have-nonzero-cycle-index.md)

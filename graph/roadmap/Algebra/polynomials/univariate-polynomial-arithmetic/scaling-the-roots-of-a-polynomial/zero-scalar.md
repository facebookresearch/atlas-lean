# Scaling by zero keeps the leading monomial

Let $p$ be a polynomial over a unital semiring $R$. Write $c$ for its leading coefficient and $d$ for its natural degree, with $c=0_R$ and $d=0$ for the zero polynomial. Scaling its roots by the zero scalar gives

$$S_0(p)=cX^d.$$

The equality refers to the coefficient transformation, so it is defined without forming a quotient by the scale.

## Sources

- Andreas Gathmann, [*Algebraic Geometry*](https://agag-gathmann.math.rptu.de/class/alggeom-2021/alggeom-2021.pdf), TU Kaiserslautern notes 2021/22, Construction 6.25(b), p. 50, for the homogeneous coefficient expansion over a field, whose term of degree zero in the homogenizing variable is the highest-degree part. Here there is a single polynomial variable and the semiring statement includes $p=0$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.scaleRoots_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L108 "Polynomial.scaleRoots_zero").

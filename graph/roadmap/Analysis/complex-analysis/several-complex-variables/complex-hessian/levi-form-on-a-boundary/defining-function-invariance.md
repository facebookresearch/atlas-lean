# The inertia does not depend on the defining function for the chosen side

At a point $p$ of the smooth boundary of an open set $U\subseteq\mathbb C^n$, any two smooth real defining functions that are negative on $U$ give the same inertia on the complex tangent space. Thus Levi pseudoconvexity and strong pseudoconvexity at $p$ do not depend on which of those defining functions is used. The forms themselves need not be equal.

## Depends on

- [Levi form on the complex tangent of an oriented boundary](oriented-boundary-levi-form.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)

## Proof depends on

- [Leibniz rule for Wirtinger derivatives](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): apply the product rule to the local multiple of the defining function when restricting its mixed Hessian to the common complex tangent.
- [Same-side defining functions differ by a positive smooth factor](same-side-defining-functions-positive-factor.md)

## Expansion


The positive-factor lemma gives the local identity $\widetilde r=gr$ with $g>0$ for two defining functions negative on the same side. To complete the proof of Proposition 2.3.6 as requested in Exercise 2.3.8 (p. 68), identify the common complex tangent, use the Wirtinger product rule to compare the restricted Hessians there, and deduce that the positive rescaling preserves inertia.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, §2.3, Definition 2.3.5, p. 66, and Proposition 2.3.6, p. 68](https://www.jirka.org/scv/scv.pdf#page=66). The proposition states invariance for the chosen side; its proof is posed as an exercise in Exercise 2.3.8, p. 68. The nonvanishing-factor comparison is posed as an exercise in §2.2, Exercise 2.2.2(a), p. 56; positivity for the same side appears in the hint to Exercise 2.2.4, p. 59.

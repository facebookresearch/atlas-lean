# Denjoy distortion and wandering intervals

An irrational circle homeomorphism can have open intervals whose integer iterates are all disjoint. Denjoy's argument compares lengths on the two sides of a single iterate: distortion control prevents both the forward and backward images of a gap from becoming short. The resulting rotation coordinate is a homeomorphism; no differentiability of that coordinate follows here.

## Expansion

- Identify the circle arc supremum for $\log f'$ with the ordered total variation of $g=\log F'$ on $[0,1]$, where $F$ is a real lift. For a $C^2$ diffeomorphism, use the continuously differentiable variation formula to obtain $V=\int_0^1 |g'(s)|\,ds<\infty$.
- Account for the return geometry in the two-sided gap estimate. Choose positive integers $n$ at which the distance from $na$ to $0$ is strictly smaller than at all earlier positive times. The shorter arc joining $-na$ and $0$ has pairwise interior-disjoint translates under the first $n$ rotation iterates, starting with the identity. Use the cyclic order of the corresponding orbit points to select the arc joining $f^{-n}(x)$ and $x$ with the same disjointness property, for every $x$ in the gap $I$.
- Turn the two-sided estimate into $|f^n(I)|+|f^{-n}(I)|\ge 2e^{-V/2}|I|$ by integration and the arithmetic–geometric mean inequality, with $|\cdot|$ denoting arclength on the unit circle. The integer iterates of a wandering gap are pairwise disjoint and have total length at most one, so infinitely many such pairs are impossible. Deduce that an orientation-preserving $C^1$ circle diffeomorphism of irrational rotation number with $\log f'$ of bounded variation is topologically conjugate to its rotation, including the $C^2$ case. This gives no differentiability of the conjugacy.
- Give a proof of the existence, for every irrational rotation number and every $0<\eta<1$, of a nontransitive orientation-preserving $C^1$ circle diffeomorphism with $\eta$-Hölder derivative. Here nontransitivity means there is no dense orbit. The affine orbit insertion gives a topological example, not this derivative estimate, and the Hölder claim does not furnish an example with Lipschitz derivative.

## Depends on


- [Fibres of the irrational rotation coordinate](../circle-homeomorphisms/irrational-rotation-fibres.md)
- [Hölder continuity](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder.md), applied to the derivative with exponent $\eta$.
- [Bounded variation on an ordered set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Total variation on the circle](circle-arc-variation.md)
- [Rotation number of a lift](has-rotation-number.md)

## Proof depends on


- [Variation of a continuously differentiable curve on an interval](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/e-variation-on-icc-eq-of-real-integral-n.md)
- [Derivative distortion on disjoint arc iterates](distortion-on-disjoint-iterates.md)
- [Two-sided derivative distortion on a gap](two-sided-distortion-on-a-gap.md)
- [A wandering interval by orbit insertion](wandering-interval-by-orbit-insertion.md)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, Theorem 9.4 and remark (1), p. 211 ($C^2$ statement and bounded-variation extension); pp. 215–217 (orbit insertion, Proposition 9.7, Lemma 9.8 and the length argument). Proposition 9.7 states the Hölder existence result and refers elsewhere for its proof; the affine insertion on p. 215 is the topological example.

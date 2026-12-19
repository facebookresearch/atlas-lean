# Logarithms of multiplicative data have integral discrepancy on triple overlaps

After refining the open cover for multiplicative Cousin data so that the open sets and their nonempty pairwise intersections are simply connected, take holomorphic logarithms $b_{ij}$ of $h_{ij}$ with $b_{ji}=-b_{ij}$. On every connected component of a nonempty triple overlap one has

$$b_{ij}+b_{jk}+b_{ki}=2\pi i\,m_{ijk}$$

for an integer constant on that component.

## Depends on

- [Multiplicative Cousin data and holomorphic splittings](multiplicative-difference-data.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Simply connected space](../../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [A continuous logarithm on a simply connected open set](../../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/continuous-logarithm-on-a-simply-connected-open-set.md): a global continuous lift of each $h_{ij}$ on its nonempty simply connected overlap.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative at $b_{ij}(z)$ is multiplication by the nonzero value $h_{ij}(z)$.
- `HasFDerivAt.of_comp_of_leftInverse`: for the continuous lift $b_{ij}$, the local identity $\exp\circ b_{ij}=h_{ij}$ and the left inverse given by multiplication by $1/h_{ij}(z)$ supply the complex Fréchet derivative of the lift at $z$.
- [Reciprocal of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/reciprocal-of-the-complex-exponential.md): opposite branches for the reversed indices.
- [Addition law for the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): the triple sum has exponential $h_{ij}h_{jk}h_{ki}$.
- [Fibres of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md): the fibre over $1$ is $2\pi i\mathbb Z$.
- `NormedSpace.discreteTopology_zmultiples`: the integer multiples of $2\pi i$ form a discrete subgroup of $\mathbb C$.
- `IsPreconnected.constant_of_mapsTo`: on each connected component, the continuous sum with image in this discrete subgroup is constant.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=154), v4.5 (December 9, 2026), §4.6, Definition 4.6.7, p. 154 (the two product identities), and [the discussion after Proposition 4.6.8, p. 155](https://www.jirka.org/scv/scv.pdf#page=155) (the refinement, opposite branches and triple sum). The integer is taken component by component.
- Mathlib, [differentiating a continuous inner map using a left inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/OfCompLeft.lean#L92-L99), [the exponential kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L162-L171 "Complex.exp_eq_one_iff"), [discreteness of integer multiples](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Basic.lean#L93-L107) and [constancy for a discrete image on a preconnected set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/TotallyDisconnected.lean#L345-L354).

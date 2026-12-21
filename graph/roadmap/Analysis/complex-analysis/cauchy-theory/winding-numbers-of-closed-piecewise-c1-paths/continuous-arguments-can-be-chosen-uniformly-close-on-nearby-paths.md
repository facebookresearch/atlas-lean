# Continuous arguments can be chosen uniformly close on nearby paths

Fix a continuous path $\gamma:[a,b]\to\mathbb C$ avoiding $p$, and a continuous real argument $\theta$ of $\gamma-p$, so that $e^{i\theta(t)}=(\gamma(t)-p)/|\gamma(t)-p|$. For each $\varepsilon>0$ there is a $\delta>0$ with the following property. If a continuous path $\sigma:[a,b]\to\mathbb C$ also avoids $p$ and $|\sigma(t)-\gamma(t)|<\delta$ throughout $[a,b]$, then $\sigma-p$ has a continuous real argument $\psi$ satisfying

$$|\psi(t)-\theta(t)|<\varepsilon\qquad(a\le t\le b).$$

The paths need not be closed or have the same endpoints. The conclusion chooses an argument of the new path; it does not prescribe its initial value in advance.

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the paths are continuous on the same compact parameter interval.
- [Argument of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md): the angles are real-valued lifts, not principal arguments taken independently at each parameter value.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): near each path point a rotation puts $z-p$ in the right half-plane. Rotating back gives a local logarithm on a disc whose closure avoids $p$.
- [Partition of an interval](../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md): subdivide the parameter interval so each closed piece maps into a disc with a branch on a slightly larger disc. A sufficiently fine subdivision works by a Lebesgue number for the inverse-image cover.
- [Branch values and the principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/branch-values-and-the-principal-logarithm.md): shift the first branch by a multiple of $2\pi i$ to match the given initial angle, and each successive branch to match its predecessor at the switching point. The difference is continuous with values in $2\pi i\mathbb Z$, hence constant on the connected overlap of the two discs. The original argument agrees with these imaginary parts by the same reasoning on the parameter subintervals.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): on each closed subinterval the distance of the path to the edge of its assigned disc has positive minimum. The branches are uniformly continuous on the closed discs. Choose one positive tolerance smaller than all the margins and small enough for every branch to vary by less than the requested angle error. Its imaginary parts then give matching arguments on the perturbed pieces.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=111), v1.10 (November 5, 2026), §4.5, Lemma 4.5.5 and proof, printed p. 111. The construction reuses the finite chain of local logarithms from [Lemma 4.5.3, p. 110](https://www.jirka.org/ca/ca.pdf#page=110).
- Pinned Mathlib: [Lebesgue number for a compact metric set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Lemmas.lean#L120-L124), [Heine–Cantor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/HeineCantor.lean#L48-L55), and [equality of exponential values](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L192-L195).

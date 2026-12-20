# Two geometric series with different convergence sets in two complex variables

For a power series in $z=(z_1,z_2)\in\mathbb C^2$, let $W$ be its set of absolute convergence, and call $\operatorname{int} W$ its domain of convergence. Write $\mathbb D=\{w\in\mathbb C:|w|<1\}$.

For $\sum_{k=0}^{\infty}z_1 z_2^k$, the absolute-convergence set is

$$W=(\mathbb C\times\mathbb D)\cup(\{0\}\times\mathbb C).$$

Its interior is $\mathbb C\times\mathbb D$. The set $W$ is neither open nor closed, and its closure differs from the closure of its interior.

For $\sum_{k=0}^{\infty}z_1^k z_2^k$, the absolute-convergence set is already open: it is $\{(z_1,z_2): |z_1z_2|<1\}$. In this case the domain of convergence is not a polydisc with finite radii about any center: the constraint is on the product of the moduli, rather than separate bounds on the two coordinates.

## Depends on

- [A polydisc with permitted whole-plane factors](../wirtinger-derivatives-and-the-cauchy-green-trans/dolbeault-exactness-on-product-discs/possibly-unbounded-polydisc.md): use finite positive radii for the comparison here.
- [Has L1 Bound](../rings-of-convergent-power-series/has-l1-bound.md): absolute convergence tests finiteness of the sum of the moduli of the monomials.
- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): the strict inequality defining the open unit disc excludes the unit circle.
- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): the domain of convergence takes the interior in the ambient complex two-space.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the two closures in the first example are taken in that same space.
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): points of a coordinate axis can belong to a set without belonging to its interior.

## Proof depends on

- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): the nonnegative geometric ratios are $|z_2|$ and $|z_1z_2|$, respectively. In the first example the multiplier $|z_1|$ can be zero, making every term zero regardless of the ratio.
- [Terms of a convergent series tend to zero](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum-tendsto-zero.md): when the ratio is at least one and the multiplier is nonzero, the terms of the real series of absolute values do not tend to zero.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=24), version 4.5 (December 9, 2026), §1.2, Examples 1.2.4 and 1.2.5 and Figure 1.4, p. 24. The definition as an interior is in the final paragraph on p. 23. The finite-radius convention is Definition 1.1.1, p. 13.
- Pinned Mathlib: [the geometric summability criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L502-L513 "summable_geometric_iff_norm_lt_one"), applied to the scalar absolute values. It does not state either two-variable convergence set.

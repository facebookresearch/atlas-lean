# Corner compatibility for continuous characteristic traces

Consider the separated constant-speed system on $t>0$, $x>\mu t$ with initial data $G$ and wall data $H$ continuous up to the corner, forcing continuous on the closed domain, and noncharacteristic wall $x=\mu t$. For a constant real boundary matrix $C$, express $CV=H$ in the same characteristic coordinates as $V(x,0)=G(x)$ and suppose the block of $C$ acting on the components of speed greater than $\mu$ is invertible. Along characteristics meeting the initial line take the initial value at the foot and evolve by variation of constants. In a wall-fed region $\mu t<x<\lambda_jt$, $\lambda_j>\mu$, start at $s=(\lambda_jt-x)/(\lambda_j-\mu)$ from the corresponding component of $C_>^{-1}(H(s)-C_<V_<(\mu s,s))$ and evolve by the same formula; here $C_<$ and $C_>$ act on the slower and faster components, respectively. This construction in the open domain is continuous across the rays from the corner if and only if $CG(0)=H(0)$. This is a value condition, not a condition for differentiability across those rays.

## Depends on

- [Boundary block for traces not fixed by initial data](boundary-block-for-traces-not-fixed-by-initial-data.md): specifies the initial or boundary value used by the characteristic construction.
- [Initial and wall data for separated characteristics](initial-and-wall-data-for-separated-characteristics.md): specifies the initial or boundary value used by the characteristic construction.
- [Components of a separated hyperbolic system](components-of-a-separated-hyperbolic-system.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Variation of constants on a compact interval](../../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): the initial-side starting vector for the faster components tends to $G_>(0)$. The wall-side one tends to $C_>^{-1}(H(0)-C_<G_<(0))$. These are equal exactly when $CG(0)=H(0)$. A nonzero component mismatch persists along its corner ray, since the homogeneous scalar multiplier is $e^{-\alpha_jt}\ne0$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): as the point tends to a point of a corner ray from either side, parameterize the characteristic segments on $[0,1]$. The starting times tend to zero and the segments tend to the same limiting segment. On a compact neighborhood the continuous forcing is bounded, so the weighted forcing integrals have the same limit. The same argument gives continuity within each region.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=105), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.8.5, compatibility statement and following qualification on p. 95, with the nondegeneracy condition of §2.8.4. The continuity criterion is stated in §2.8.5 before Problem 2.8.1; its proof is posed as an exercise in Problem 2.8.1(a), p. 95. No derivative compatibility condition is claimed here.

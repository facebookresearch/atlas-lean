# The maximal monotone graph lifted to finite-measure L2

Let μ be finite and A⊂H×H maximal monotone. The graph A_μ⊂L²(μ;H)×L²(μ;H) defined by a(t)∈A(u(t)) almost everywhere is maximal monotone.

## Proof sketch

Integrate the pointwise monotonicity inequality. For w∈L² and λ>0, put u=J_λ∘w. Continuity of J_λ preserves almost-everywhere strong measurability; ||u||≤||w||+||J_λ0||, so u∈L² because μ is finite. Then a=(w-u)/λ belongs to L² and a(t)∈A(u(t)) almost everywhere. Thus I+λA_μ is onto L². The Hilbert Minty theorem applied to the native L2 Hilbert space proves maximality.

## Depends on

- [Inner product on Bochner L2](../../../../../MeasureTheory/lp-spaces/l-two-inner-products/inner-product-on-l-two.md)
- [Maximality of a monotone relation](../../graphs-and-maximality/maximal-monotone-dual-relation.md)

## Proof depends on

- [Minty range characterization in a Hilbert space](../../graphs-and-maximality/minty-hilbert-range-characterization.md)
- [Firm nonexpansiveness of a monotone resolvent](../../resolvents-and-yosida-approximations/resolvent-firm-nonexpansiveness.md)
- [Yosida approximation of a maximal monotone relation](../../resolvents-and-yosida-approximations/nonlinear-yosida-approximation.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.8) and Theorem1.2, printed p.179; read graph/maximality/resolvent inputs to the explicit strong-evolution deduction.

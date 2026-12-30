# Vanishing of higher bounded Hochschild cohomology with self coefficients, as a statement

Let $M$ be a complex von Neumann algebra (in the source, a $W^*$-algebra with the compatible star order), and $k\geq2$ an integer. A cochain is a complex bounded multilinear map $M^k\to M$. For an $m$-linear cochain $h$, use

$$
(dh)(x_0,\ldots,x_m)=x_0h(x_1,\ldots,x_m)+\sum_{j=0}^{m-1}(-1)^{j+1}h(x_0,\ldots,x_jx_{j+1},\ldots,x_m)+(-1)^{m+1}h(x_0,\ldots,x_{m-1})x_m.
$$

This is the statement that every bounded $k$-linear $f$ satisfying $df=0$ pointwise has a bounded complex $(k-1)$-linear primitive $g$ with $dg=f$ pointwise. The norm continuity is ordinary bounded multilinearity, not an extra separate-normality assumption. The coefficient bimodule is $M$ itself.

Christensen, Pop, Sinclair and Smith (2003) recall that, after the Kadison–Sakai theorem gave $H^1(\mathcal M,\mathcal M)=0$, "It was natural to conjecture that the higher cohomology groups $H^n(\mathcal M,\mathcal M)$ also vanish", and that after the work of Johnson, Kadison and Ringrose and later reductions "the conjecture remains open only for type $II_1$ von Neumann algebras". A proof has been claimed in an OpenAI preprint, "Vanishing of higher bounded Hochschild cohomology" (23 September 2026).

## Depends on

- [Bounded Hochschild cohomology with self coefficients](../von-neumann-algebras/bounded-hochschild-cohomology-with-self-coefficients.md)

## Expansion

The [bounded cohomology definition](../von-neumann-algebras/bounded-hochschild-cohomology-with-self-coefficients.md) identifies the quotient expressed by the pointwise statement. The published [vanishing theorem for property Γ factors](../von-neumann-algebras/property-gamma-bounded-hochschild-vanishing.md) covers a special case; its proof uses [joint tracial continuity of scalar matrix coefficients](../von-neumann-algebras/joint-tracial-continuity-of-multilinear-matrix-coefficients.md). Add source-backed pages for the remaining definitions and intermediate results in the cited preprint's argument for general von Neumann algebras.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.BoundedHochschild.KadisonRingrose.main_result` in the challenge file [lean/ComparatorChallenges/KadisonRingrose.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KadisonRingrose.lean#L30-L36), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KadisonRingrose.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/295.md)
- E. Christensen, F. Pop, A. M. Sinclair and R. R. Smith, *Property Γ factors and the Hochschild cohomology problem*, Proc. Natl. Acad. Sci. USA 100 (2003), 3865–3869, <https://doi.org/10.1073/pnas.0737489100>: Section 1.
- OpenAI, *Vanishing of higher bounded Hochschild cohomology* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Vanishing-of-higher-bounded-Hochschild-cohomology-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.

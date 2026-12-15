# A realizability topos is the exact completion of its partitioned assemblies

Let $A$ be a [partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md), and let $\mathbf{PAsm}(A)$ be the category of [partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md) on $A$. Assuming the axiom of choice, the [standard realizability topos](standard-realizability-topos.md) $\mathbf{RT}(A)$ is [equivalent](../../categories-and-functors/equivalence-of-categories.md) to the exact completion $\mathbf{PAsm}(A)_{\mathrm{ex}}$ of $\mathbf{PAsm}(A)$.

The source states this result for the realizability topos built from the realizability tripos, over partial combinatory algebras in a more general sense than the one used here.

## Depends on

- [Partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)
- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)
- [Equivalence of categories](../../categories-and-functors/equivalence-of-categories.md)

## Proof depends on

None.

## Expansion

- Define the exact completion of a finite-limit category (Frey, Section 4).
- Define the realizability topos $\mathbf{RT}_{\mathrm{trip}}(A)$ obtained from the realizability tripos on $A$ by the tripos-to-topos construction (used without definition in Longley, the opening of Section 1.3, citing Hyland, Johnstone and Pitts, *Tripos theory*).
- Prove that $\mathbf{RT}(A)$ is equivalent to $\mathbf{RT}_{\mathrm{trip}}(A)$ (used without proof in Longley, the opening of Section 1.3, citing Hyland, Johnstone and Pitts, *Tripos theory*).
- Prove that $\mathbf{RT}_{\mathrm{trip}}(A)$ is equivalent to $\mathbf{PAsm}(A)_{\mathrm{ex}}$ (used without proof in Frey, Theorem 4.2, citing Robinson and Rosolini, *Colimit completions and the effective topos*, 2.2 and 4.2, and Hofstra and van Oosten, *Ordered partial combinatory algebras*, Section 2.3).

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2) (2 August 2018), whose numbering and pages are cited here: Definition 2.7 (pp. 5–6; partial combinatory algebras in Frey's sense); Section 4, the definitions of exact categories and of exact completion (p. 12); Theorem 4.2 and the remark after it (p. 13).
- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download) in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402); page numbers are those printed in the thesis: the opening of Section 1.3 (p. 45).

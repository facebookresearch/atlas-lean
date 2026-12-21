# The refinement test for epimorphisms: statement

For $f:X\to Y$ in an abelian category, $f$ is an epimorphism if and only if every arrow $y:A\to Y$ admits an epimorphism $p:B\to A$ and an arrow $x:B\to X$ with $y\circ p=f\circ x$. The object $B$ and both arrows may depend on $y$.

Source: Mathlib, [`CategoryTheory.epi_iff_surjective_up_to_refinements`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Refinements.lean#L81 "CategoryTheory.epi_iff_surjective_up_to_refinements").

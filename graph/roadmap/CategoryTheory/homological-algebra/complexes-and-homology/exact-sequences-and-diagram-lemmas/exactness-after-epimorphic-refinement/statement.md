# Exactness after epimorphic refinement — statement

Let $K$ be a complex in an abelian category and fix a degree $j$. Set $i=c.\mathrm{prev}(j)$ and $k=c.\mathrm{next}(j)$ for its shape $c$. If there is no incoming or outgoing edge, the corresponding index defaults to $j$ and that differential is zero; the criterion still applies. It is exact at $j$ exactly when every arrow $x:T\to K_j$ killed by $d_{jk}$ admits an epimorphism $e:T'\to T$ and a map $y:T'\to K_i$ with $xe=d_{ij}y$.

Source: Mathlib, [`HomologicalComplex.exactAt_iff_exact_up_to_refinements`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Refinements.lean#L30 "HomologicalComplex.exactAt_iff_exact_up_to_refinements").

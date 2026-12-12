# Genus-filtered topological RNA structures: generating functions and arc statistics

Li and Reidys study genus-filtered topological RNA structures through a genus-$0$ generating
function, shape series, substitution identities, singularity analysis and a Gaussian limit for the
number of arcs. The individual results are stated on the pages below.

## Results

- [The bivariate generating function $\mathbf{D}_g$](../gen-fun.md)
- [Genus-$0$ functional equation](../gen-fun-zero-functional-equation.md)
- [Shapes are counted by the Huang–Reidys polynomial](../shape-series-eq-shape-formula.md)
- [Shape decomposition of $\mathbf{D}_g$](../gen-fun-shape-decomposition.md)
- [Singular expansion of $\mathbf{D}_g$](../singular-expansion.md)
- [Central limit theorem for the number of arcs](../normalized-arc-cdf-clt.md)

## Remarks

The source's claims beyond the results above. Theorem 10 (§5) states: “Suppose $g,\lambda,r\ge 1$
and $\lambda\le r+1$. Then the generating functions $D_g^i(x,y)$ are given by
$D_g^i(x,y)=D_0^i(x,y)S_g\bigl(h^i(x,y,D_0^i(x,y))\bigr)$, where $h^i(x,y,z)$ are
rational function in $x,y$ and $z$ and given in Table 2.” Theorem 11 (§5) states: “Suppose
$g,\lambda,r\ge 1$ and $\lambda\le r+1$. Then $D_g^i(x,y)$ has the singular expansion
$D_g^i(x,y)=\delta_g(y)(\rho_i(y)-x)^{-(6g-1)/2}(1+o(1))$, as $x\to\rho(y)$, uniformly for
$y$ restricted to a neighborhood of $1$, where $\rho_i(y)$ is the dominant singularity of
$D_0^i(x,y)$ for secondary structures.” Theorem 12 (§5) states: “For any $g,\lambda,r\ge 1$
and $\lambda\le r+1$, the distribution of stacks, hairpin loops, bulge loops, interior loops and
multi-loops in genus $g$ structures satisfies the central and local limit theorem with mean $\mu n$
and variance $\sigma n$, where $\mu$ and $\sigma$ are the same as those of secondary structures.”

Section 7 states: “The four irreducible shadows of genus one naturally correspond to four types of
pseudoknots. They are H-type pseudoknots, kissing hairpins (K-type), 3-knots (L-type) and 4-knots
(M-type).” Theorem 14 (§7) states: “For any $g\ge 1$, the expectation of H-, K-, L- and M-type
pseudoknots in uniformly generated structures of genus $g$ is $O(n^{-1})$, $O(n^{-1/2})$,
$O(n^{-1/2})$ and $O(1)$, respectively.”

## Sources

- Thomas J. X. Li and Christian M. Reidys, “Statistics of topological RNA structures”, *Journal of Mathematical Biology* 74 (2017), 1793–1821, <https://doi.org/10.1007/s00285-016-1078-1>.
- Thomas J. X. Li and Christian M. Reidys, “Statistics of topological RNA structures”, arXiv:1606.06956v1 (2016), Section 2 (basic facts, genus-0 generating function), Section 3 (shape decomposition and singular expansion of $\mathbf{D}_g$), Section 4 (central limit theorem for arcs), Section 5, Theorems 10–12 (loop statistics), Sections 6–7 and Theorem 14 (block decomposition and irreducible shadows), <https://doi.org/10.48550/arXiv.1606.06956>.

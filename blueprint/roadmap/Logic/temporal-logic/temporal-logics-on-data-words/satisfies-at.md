# Finite-word satisfaction at a position

A word `w` of length `n + 1` carries a letter
and a valuation `Attr → Value` at each position, indexed from zero. An atom tests the current
letter, and negation and conjunction have their usual meanings. Next requires a successor in
`w`. For until, the right operand holds at a position $k \ge i$ of `w`, and the left operand
holds at every $j$ with $i \le j < k$, using the same register throughout. Freeze at $x$ replaces
the register for the body by the current valuation restricted to $\mathrm{cl}(x)$. A check at
$x$ fails on an empty register; otherwise for some $y$ below or equal to the stored root, the
restriction of the register to $\mathrm{cl}(y)$ is equivalent to the current valuation on
$\mathrm{cl}(x)$. No finiteness of the types or antisymmetry of the attribute order is required.
See Decker and Thoma, §2, “Semantics of LTL↓qo” (extended version, pp. 5–6).

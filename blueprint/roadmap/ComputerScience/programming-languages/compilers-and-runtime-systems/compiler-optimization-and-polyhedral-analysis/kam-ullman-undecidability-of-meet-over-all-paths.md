# Undecidability of the meet-over-all-paths solution for monotone frameworks

While iterative fixed-point computation computes the meet-over-all-paths (MOP) solution exactly for distributive dataflow frameworks, no algorithm can compute the MOP solution for every finite-height monotone dataflow framework—even for constant propagation.

Consider a [monotone dataflow framework](../../static-program-analysis-and-termination/static-analysis/monotone-frameworks-and-the-worklist-algorithm.md) $D = (L, \wedge, F)$ where $L$ is a finite-height meet-semilattice (hence satisfying the descending chain condition) and every transfer function $f \in F$ is monotone ($x \le y \implies f(x) \le f(y)$) but not necessarily distributive ($f(x \wedge y) \le f(x) \wedge f(y)$ may be strict). Recall the [meet-over-all-paths solution](../../static-program-analysis-and-termination/static-analysis/meet-over-all-paths-versus-the-fixed-point.md)

$$
\mathrm{MOP}(u) = \bigwedge_{p \in \mathrm{Path}(n_0, u)} f_p(\iota).
$$

**Theorem (Kam and Ullman, 1977, Theorem 7).** There exists a finite-height monotone dataflow framework $(L, \wedge, F)$—specifically, integer constant propagation over finitely many program variables—for which no algorithm takes an arbitrary flow-graph instance $(G, M)$ and computes $\mathrm{MOP}(u)$ at every node $u$ of $G$.

By contrast, the [work-list algorithm](../../static-program-analysis-and-termination/static-analysis/monotone-frameworks-and-the-worklist-algorithm.md) terminates on finite-height monotone frameworks and computes the maximum fixed point, which safely approximates the MOP solution ([MOP versus the fixed point](../../static-program-analysis-and-termination/static-analysis/meet-over-all-paths-versus-the-fixed-point.md)); so for some non-distributive analyses, such as constant propagation, the fixed point is computable while the MOP solution is not.

## Proof sketch

Reduce from the *Modified Post Correspondence Problem* (MPCP) over a decimal digit alphabet $\{1, \dots, 9\}$ (avoiding digit $0$ so distinct nonempty strings encode to distinct positive integers without leading-zero collisions). Given an MPCP instance $\{(u_1, v_1), \dots, (u_k, v_k)\}$ requiring solutions to start with pair $1$, build a flow graph that initializes $x := \llbracket u_1 \rrbracket$ and $y := \llbracket v_1 \rrbracket$ before entering a loop (eliminating the empty-path collision $x = y$), where each of the $k$ loop branches appends $\llbracket u_i \rrbracket$ to $x$ and $\llbracket v_i \rrbracket$ to $y$ via affine arithmetic updates ($x := 10^{|u_i|} x + \llbracket u_i \rrbracket$, $y := 10^{|v_i|} y + \llbracket v_i \rrbracket$). At the loop exit, a test statement computes $z := 0 \text{ if } x = y \text{ else } 1$ (or an arithmetic constant-propagation transfer function that maps $x - y = 0$ to $0$ and $x - y \ne 0$ to $1$). Along every finite concrete path $p$, $x$ and $y$ take exact integer values, so $\mathrm{MOP}(\text{exit})(z) = 1$ if and only if no nonempty path yields $x = y$—i.e., if and only if the MPCP instance has no solution. Because MPCP is undecidable, $\mathrm{MOP}$ is undecidable.

## Depends on

- [Monotone frameworks and the work-list algorithm](../../static-program-analysis-and-termination/static-analysis/monotone-frameworks-and-the-worklist-algorithm.md)
- [The meet-over-all-paths solution versus the fixed-point solution](../../static-program-analysis-and-termination/static-analysis/meet-over-all-paths-versus-the-fixed-point.md)
- [Constant propagation, constant folding and definite initialization](../../static-program-analysis-and-termination/static-analysis/constant-propagation-constant-folding-and.md)

## Proof depends on

- [The meet-over-all-paths solution versus the fixed-point solution](../../static-program-analysis-and-termination/static-analysis/meet-over-all-paths-versus-the-fixed-point.md)
- [MPCP is undecidable](../../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-mpcp.md)

## Sources

- J. B. Kam and J. D. Ullman, "Monotone Data Flow Analysis Frameworks", *Acta Informatica* 7(3):305–317, 1977, [doi:10.1007/BF00290339](https://doi.org/10.1007/BF00290339), Section 6, Theorem 7.
- F. Nielson, H. R. Nielson and C. Hankin, *Principles of Program Analysis*, Springer, 1999, [doi:10.1007/978-3-662-03811-6](https://doi.org/10.1007/978-3-662-03811-6), Section 2.4 (Undecidability of the MOP solution for constant propagation).

# Shape abstraction with pointer arithmetic

*Shape abstraction with pointer arithmetic* enriches separation-logic heap models with block-bounds assertions, array segments, and integer offset constraints so that shape analyses can verify low-level systems code—such as memory allocators and intrusive container macros—that computes addresses by adding or subtracting offsets.

In a block-offset memory model, memory consists of disjoint contiguous allocated regions $\mathrm{blk}(b, e)$ spanning the half-open address range $[b, e)$ (with $b \le e$; empty when $b = e$), together with array-segment predicates $\mathrm{arr}(b, e)$ and individual offset points-to assertions $(b + k) \mapsto v$. Splitting and coalescing axioms govern contiguous regions:

$$\mathrm{blk}(b, e) \iff \mathrm{blk}(b, m) \ast \mathrm{blk}(m, e) \qquad (b \le m \le e),$$

allowing an allocator or pointer-traversing loop to carve off or merge variable-sized chunks while keeping spatial disjointness intact. Dereferencing a computed pointer $p + \delta$ is safe iff the symbolic state entails an allocated block or points-to cell containing $p + \delta$, enabling combined verification of shape invariants and spatial bounds safety.

## Depends on

- [Symbolic heaps with list segments](../symbolic-heaps-and-bi-abduction/symbolic-heaps-with-list-segments.md)

## Proof depends on

None.

## Sources

- J. Brotherston, N. Gorogiannis and M. Kanovich, "Biabduction (and Related Problems) in Array Separation Logic", *Proceedings of CADE-26*, LNCS 10395, Springer, 2017, pp. 472–490, [DOI 10.1007/978-3-319-63046-5_29](https://doi.org/10.1007/978-3-319-63046-5_29), Sections 2–3.
- J. Berdine, C. Calcagno and S. Ishtiaq, "SLAYER: Memory Safety for Systems-Level Code", *Proceedings of CAV 2011*, LNCS 6806, Springer, 2011, pp. 178–183, [DOI 10.1007/978-3-642-22110-1_15](https://doi.org/10.1007/978-3-642-22110-1_15), Section 2.

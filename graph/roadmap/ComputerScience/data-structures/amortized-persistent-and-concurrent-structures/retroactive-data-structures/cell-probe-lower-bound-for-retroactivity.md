# Cell-probe lower bound for partial retroactivity

In the setting of Demaine, Iacono and Langerman's Theorem 3, there is a word-register data structure whose ordinary updates and queries take $O(1)$ time on a word RAM and $O(\log n)$ on a pointer machine with arithmetic on words. A partially retroactive implementation of the same operations in their cell-probe model, with cells of at least $\log_2 n$ bits, needs $\Omega(\sqrt{r/\log r})$ amortized time for updates or queries. Here $n$ is the maximum number of elements present at any single time, and $r$ counts the updates after the point of a retroactive edit. As in the source, edits are restricted to valid ones: every update of the edited history must be legal in the state that replay reaches just before it.

## Depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)
- [Replaying retroactive update histories](replaying-retroactive-update-histories.md)
- Word registers start at zero. An update assigns a word or the sum or product of two registers to a named register; a query reads a named register.
- [The cell-probe model](../../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- The fixed word-register update sequence computing convolution in the setting of Demaine, Iacono and Langerman, §3.1, proof of Theorem 3.
- The dynamic-convolution lower bound in the setting invoked by Theorem 3, with compatible arithmetic, input words and cell width.

## Proof sketch

The cited theorem uses a data structure with $O(n)$ word registers. A nonretroactive operation touches a constant number of named registers and performs at most one word arithmetic operation. The word RAM accesses the registers directly, and the pointer machine can use a balanced search tree to find a named register.

In the source's reduction, a fixed convolution sequence follows the input assignments. Replacing an input word edits its earlier assignment; querying an output reads the corresponding present register. Each simulated dynamic operation requires a constant number of history edits or present queries. With a suffix of length $\Theta(n\log n)$ and only $O(n)$ prefix assignments, $r=\Theta(n\log n)$. The source uses the dynamic-convolution probe lower bound $\Omega(\sqrt n)$, which then becomes $\Omega(\sqrt{r/\log r})$.

This is the stated theorem and the outline of its source's reduction. [Convolution as a fixed update suffix](convolution-as-a-fixed-update-suffix.md) provides one explicit exact arithmetic example; it does not establish that the dynamic-convolution lower bound holds over every such field or word representation. A stand-alone reduction would need to match the exact transform arithmetic and input alphabet to the lower bound at the same cell width. The paper transfers its probe bound to the word RAM and the arithmetic pointer machine at compatible widths. This is not the [linear bound in algebraic and RAM models](linear-lower-bound-for-retroactivity.md), which uses a different witness.

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, “Retroactive data structures”](https://doi.org/10.1145/1240233.1240236), *ACM Transactions on Algorithms* 3(2), Article 13, 2007, §3.1, Theorem 3 and its proof.
- G. S. Frandsen, J. P. Hansen and P. B. Miltersen, “Lower bounds for dynamic algebraic problems”, *Information and Computation* 171(2) (2001), 333–349, dynamic convolution as cited in the proof of Theorem 3.

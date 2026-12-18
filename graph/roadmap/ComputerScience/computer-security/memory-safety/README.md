# Memory safety

In the language of Azevedo de Amorim, Hriţcu and Pierce, a block identifier
acts as a capability. Arithmetic can change a pointer's offset but cannot
supply an identifier for an existing block. Allocation chooses an identifier
absent even from pointers stored in the current state.

- [Values and states of the memory-safe language](values-and-states.md)
- [Expressions and commands of the memory-safe language](expressions-and-commands.md)
- [Expression evaluation in the memory-safe language](expression-evaluation.md)
- [State operations for the memory-safety frame theorems](state-operations-for-frame-theorems.md)
- [Syntax and semantics of the memory-safe language](syntax-and-semantics-of-the-memory-safe-language.md)

## Extending the initial state

The frame theorems compare a run on $s_1$ with one on $s_1\cup s_2$, assuming
that $s_1$ defines the command's local variables. The success and divergence
theorems assume that $s_1$ and $s_2$ have disjoint sets of live blocks. The
error theorem assumes more: the live blocks of $s_2$ avoid every identifier of
$s_1$, including those in dangling pointers. Under this stronger separation,
Corollary 1 compares two extensions of $s_1$: the runs agree on the kind of
outcome and, on success, return the same common part up to renaming while
preserving each extension.

- [Renaming block identifiers commutes with execution](renaming-identifiers-commutes-with-execution.md) (Theorem 2)
- [Frame theorem for terminating runs of memory-safe programs](frame-theorem-for-terminating-runs.md) (Theorem 1)
- [Frame theorem for nonterminating runs of memory-safe programs](frame-theorem-for-nonterminating-runs.md) (Theorem 3)
- [Frame theorem for erroneous runs of memory-safe programs](frame-theorem-for-erroneous-runs.md) (Theorem 4)
- [Memory safety implies noninterference for unreachable memory](memory-safety-implies-noninterference-for-unreachable-memory.md) (Corollary 1)
- [Integrity-only noninterference when pointers can be cast to integers](integrity-only-noninterference-with-pointer-casts.md)

## Sources

- A. Azevedo de Amorim, C. Hriţcu and B. C. Pierce, [*The Meaning of Memory Safety*](https://doi.org/10.1007/978-3-319-89722-6_4), POST 2018, §2, pp. 82–84 (block identifiers), §3.1, Theorems 1–4, pp. 85–86 (renaming and frames), and §3.2, Corollary 1, p. 86 (noninterference). See also [arXiv:1705.07354v3](https://arxiv.org/abs/1705.07354v3), §2, pp. 4–5, §3.1, Theorems 1–4, pp. 6–7, and §3.2, Corollary 1, p. 8.

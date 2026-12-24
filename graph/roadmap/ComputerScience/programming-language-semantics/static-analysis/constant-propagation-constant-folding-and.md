# Constant propagation, constant folding and definite initialization

Constant propagation is the monotone framework over the flat lattice $\mathbb{Z}_\top^\bot$ for each variable, with transfer functions that evaluate assignments abstractly; its solution is sound: at every program point, a variable mapped to a constant $c$ has the value $c$ in every execution reaching that point. Replacing expressions whose operands are known constants by their values preserves the behavior of the program. Definite-initialization analysis, the forward must-analysis of assigned variables, is sound: under a semantics in which reading an uninitialized variable is an error, programs accepted by the analysis never read an uninitialized variable.

## Depends on

- [Small steps of IMP with uninitialized variables](classical-dataflow-analyses/definite-initialization/initialization-sensitive-imp-steps.md)
- [Definite initialization of IMP commands](classical-dataflow-analyses/definite-initialization/definite-initialization-judgment.md)

## Proof depends on

- [Soundness of definite initialization for IMP](classical-dataflow-analyses/definite-initialization/definite-initialization-soundness.md)
- [Monotone frameworks and the work-list algorithm](monotone-frameworks-and-the-worklist-algorithm.md)
- [Simulation diagrams for compiler correctness](../compilers-parsing-translation-and-code-generation/compiler-correctness/simulation-diagrams-for-compiler-correctness.md)

## Expansion

- Specify the concrete states, expression semantics and abstract transfers for integer constant propagation on the flat lattice.
- State the soundness of the resulting constants at each program point.
- Specify the folding transformation and state which program behaviours it preserves.

## Sources

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, 2022, <https://cs.au.dk/~amoeller/spa/>
- F. Nielson, H. R. Nielson and C. Hankin, *Principles of Program Analysis*, Springer, 1999

# Unique syntactic verification-condition generator

For every first-order language
`L` and variable type `Var`, there exists exactly one function on preconditions, properly
annotated commands and postconditions satisfying all five recursive clauses below. Each
clause quantifies both assertions, since recursive calls may change either assertion.

`AnnotatedCmd L Var b` has exactly five constructors and no others: `assign`, `ite`,
`whileLoop`, `seqAssign` and `seq`. The index `b` is `true` exactly for a single assignment;
conditionals, loops and all sequences have index `false`, including sequences consisting
entirely of assignments. `assign` is an assignment without an annotation; `ite` has a guard
and two annotated branches; `whileLoop` has a guard, an invariant after `do` and an annotated
body. `seqAssign` appends an assignment without an intervening assertion. `seq` appends a
command preceded by an assertion, and its final command has type `AnnotatedCmd L Var false`,
so it cannot be an assignment. Thus every nonassignment after the first command of a sequence
has a preceding assertion, and every loop has an invariant. There is no skip or empty sequence.

The five clauses give an assignment's single implication, the conditional's branch conditions,
the split at a nonassignment's annotation, backward substitution for a trailing assignment,
and the loop's entry, exit and body conditions. The output is a list of formulas of `L`, with
no commands; order and duplicate obligations are preserved. `BoundedFormula.subst` replaces
free variables while preserving bound variables, so substitution is capture-avoiding.
Classical decidability supplies equality for `Function.update`, without restricting `Var`.

## Sources

- M. Gordon, *Background reading on Hoare Logic*, University of Cambridge Computer Laboratory, 2016, §§3.3–3.4, <https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>; T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014, §12.4, <https://concrete-semantics.org/concrete-semantics-brick.pdf>, for the semantic counterpart.

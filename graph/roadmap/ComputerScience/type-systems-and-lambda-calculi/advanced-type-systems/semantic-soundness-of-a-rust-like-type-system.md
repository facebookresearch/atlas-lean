# Jung et al.: semantic soundness of a Rust-like ownership type system

Ownership and lifetimes can be given a semantic model: types are interpreted as predicates in a step-indexed separation logic, and that interpretation proves safety even for libraries whose internals break the type discipline.

**Theorem (Jung, Jourdan, Krebbers and Dreyer, 2018).** Let $\lambda_{\mathrm{Rust}}$ be a continuation-passing core language with a type system of ownership, mutable and shared borrows, and lifetimes, and let its types be interpreted as predicates in a step-indexed separation logic equipped with a lifetime logic. Then the interpretation is a semantic model of the type system: every syntactically well-typed program satisfies the semantic typing judgement (the fundamental theorem), and every semantically well-typed closed program is memory safe and data-race free. Moreover a library whose implementation is not syntactically well typed can be verified directly against the semantic interpretation of its interface, and linking it with syntactically well-typed clients preserves safety.

## Expansion

A formalization requires the operational semantics of the core language with a concurrent heap, the step-indexed separation logic with its ghost state for lifetimes and borrows, and the definition of the semantic type interpretation (own pointers, mutable and shared borrows, function types as continuation-passing specifications).

The fundamental theorem is proved by induction on typing derivations, with each rule discharged as a separation-logic entailment; adequacy of the logic then transfers the semantic judgement into the operational safety statement. Verifying an unsafe library amounts to proving the same entailments by hand for its implementation.

Key unstated prerequisites needed before this node is ready for formalization:

- A step-indexed separation logic with invariants and ghost state, and its adequacy theorem.
- The lifetime logic: borrow propositions, lifetime tokens and the rules for reborrowing and ending lifetimes.
- The semantic interpretation of ownership types and the fundamental theorem relating syntactic and semantic typing.

## Depends on

- [Syntactic type soundness](../type-soundness/syntactic-type-soundness.md)

## Proof depends on

- [Step-indexed binary logical relation and contextual approximation](../normalization-and-logical-relations/step-indexed-binary-logical-relation-and.md)
- [Syntactic type soundness](../type-soundness/syntactic-type-soundness.md)
- [Type safety of the linear lambda calculus](type-safety-of-the-linear-lambda-calculus.md)

## Sources

- R. Jung, J.-H. Jourdan, R. Krebbers and D. Dreyer, RustBelt: securing the foundations of the Rust programming language, Proceedings of the ACM on Programming Languages 2(POPL) (2018), Article 66, [https://doi.org/10.1145/3158154](https://doi.org/10.1145/3158154) (main theorems).

# Felleisen: the expressive power of programming languages

Expressiveness can be compared formally: a construct is macro-expressible when it can be defined by a local, homomorphic translation, and failures of expressibility are proved by invariants of program equivalence.

**Theorem (Felleisen, 1991).** Let $\mathcal{L}'$ be a conservative restriction of a programming language $\mathcal{L}$, that is, $\mathcal{L}'$ has a subset of the constructs of $\mathcal{L}$ and the same operational semantics on common programs. Say that $\mathcal{L}$ is macro-expressible in $\mathcal{L}'$ when there is a translation that is homomorphic on all constructs of $\mathcal{L}'$ and preserves the operational semantics. Then macro-expressibility induces a preorder on languages that is strictly finer than Turing-completeness, and non-expressibility is proved by exhibiting a property of the observational equivalence relation of $\mathcal{L}'$ that is preserved under all macro translations but violated in $\mathcal{L}$; by this method first-class control and assignable state are each not macro-expressible in the purely functional core.

## Expansion

A formalization needs the definition of a conservative restriction, of a macro (syntax-directed, homomorphic) translation, and the preservation requirement. The central technical device is a class of invariants of observational equivalence closed under macro translation, together with a demonstration that the richer language violates one of them.

The standard witnesses are a context-based observation distinguishing a state-free from a state-using program, and a similar one for control, so the formal content is a pair of inequivalence proofs in the richer language plus an invariance lemma in the poorer one.

Key unstated prerequisites needed before this node is ready for formalization:

- Conservative restrictions and macro (homomorphic, semantics-preserving) translations.
- Observational equivalence invariants that are preserved by every macro translation.
- Concrete witnesses showing that state and first-class control violate such invariants.

## Depends on

- [Contextual approximation contains every approximately adequate context-closed family](operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-approx-is-greatest.md)

## Proof depends on

- [Contextual approximation contains every approximately adequate context-closed family](operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-approx-is-greatest.md)
- [Contextual equivalence in PCF is CIU approximation in both directions](ctx-equiv-iff-mutual-ciu-approx.md)
- [Type safety of exceptions and continuations, and Griffin's correspondence](../../type-systems-and-lambda-calculi/type-soundness/type-safety-of-exceptions-and-continuations-and.md)

## Sources

- M. Felleisen, "On the expressive power of programming languages", Science of Computer Programming 17(1–3), 1991, 35–75, [https://doi.org/10.1016/0167-6423(91)90036-W](https://doi.org/10.1016/0167-6423(91)90036-W) (Sections 3–5 — macro expressibility and the non-expressibility theorems).

# Abramsky–Honda–McCusker: a fully abstract model for general references

For a call-by-value language with references to values of every type, the game model whose strategies keep well-bracketing but drop innocence and visibility is fully abstract after the intrinsic quotient; the non-innocent behaviour is carried by cell strategies.

**Theorem (Abramsky, Honda and McCusker, 1998).** Let the language be a call-by-value simply typed functional language with ground types of commands and natural numbers, function types, and a reference type $\mathsf{ref}\, A$ for every type $A$, together with allocation of a new reference initialized to a value, dereferencing and assignment, conditionals and sequencing, and no control operators (recursion is definable through references to functions). Interpret types as arenas of the call-by-value game model and terms as deterministic strategies that are well bracketed, so that every answer is to the most recent pending question, but satisfy neither the innocence condition nor the visibility condition; reference types are interpreted by read and write components, and allocation by composition with a cell strategy that answers each read with the last value written. Then:

1. (Factorization.) Every compact strategy of the model on the interpretation of a type is the composite of cell strategies with a compact innocent well-bracketed strategy; the cell strategies are the only source of non-innocent behaviour.
2. (Definability.) Every compact strategy of the model on the interpretation of a type is the denotation of a term.
3. (Full abstraction.) The model is sound and computationally adequate, and for closed terms $M, N$ of the same type, $M$ and $N$ are observationally equivalent (every closing context of command type makes both terminate or neither) if and only if $[\![M]\!]$ and $[\![N]\!]$ are equal in the quotient of the model by the intrinsic equivalence induced by termination at command type.

## Expansion

Well-bracketing is retained because the language has no control: a function call can only return to the most recently pending call, and allocation, reading and writing do not let a call return to an older pending frame. Visibility is dropped because a reference may hold a function closed over references, and a stored function can be retrieved and called in a part of the play that the current view does not show. Innocence is dropped because a read depends on the history of writes; part 1 shows that this is the only departure, every compact strategy being an innocent strategy that communicates with cells.

Definability then reduces to definability of compact innocent well-bracketed strategies, proved as for the functional fragment, and full abstraction follows from soundness, adequacy and definability by separating terms with distinct compact approximants using a definable context. A model of control in the same style drops well-bracketing instead; that language and its model are a different theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- The syntax, typing and call-by-value operational semantics of the language with general references, and observational equivalence.
- The call-by-value category of arenas and strategies, with well-bracketing, visibility and innocence as separate conditions on strategies.
- The interpretation of reference types and allocation through cell strategies, with soundness and adequacy.
- The factorization of compact strategies through cells, finitary definability, and the intrinsic quotient.

## Depends on

- [Contextual equivalence](../operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv.md)

## Proof depends on

- [Contextual equivalence](../operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv.md)
- [Abramsky–McCusker: full abstraction for Idealized Algol](full-abstraction-for-idealized-algol.md)

## Sources

- S. Abramsky, K. Honda and G. McCusker, "A fully abstract game semantics for general references", *Proceedings of the 13th Annual IEEE Symposium on Logic in Computer Science (LICS 1998)*, 334–344, [https://doi.org/10.1109/LICS.1998.705669](https://doi.org/10.1109/LICS.1998.705669) (the call-by-value game model without innocence and visibility, the factorization through cell strategies, definability and full abstraction for general references).

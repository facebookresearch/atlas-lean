# Abramsky–McCusker: full abstraction for Idealized Algol

Well-bracketed but not necessarily innocent strategies model Idealized Algol with active expressions: every compact strategy factors as a single cell strategy composed with an innocent one, giving definability and full abstraction.

**Theorem (Abramsky and McCusker, 1996).** Let Idealized Algol with active expressions be the call-by-name simply typed $\lambda$-calculus over the ground types $\mathsf{com}$ (commands), $\mathsf{exp}$ (natural-number expressions) and $\mathsf{var}$ (variables), with constants and arithmetic, conditionals, sequential composition, including sequencing of a command before an expression so that expressions may have side effects, a while loop, fixed-point operators at all types, assignment, dereferencing, block-structured local variable declaration $\mathsf{new}\; x \;\mathsf{in}\; M$, and the constructor $\mathsf{mkvar}$ forming a variable from a write method of type $\mathsf{exp} \to \mathsf{com}$ and a read method of type $\mathsf{exp}$. Interpret types as games and terms as well-bracketed strategies, without the innocence condition, with $\mathsf{var}$ interpreted as the product of a write component and a read component, and $\mathsf{new}$ interpreted by composing the strategy of the block body with the cell strategy, which answers each read with the last value written; the cell strategy is well bracketed and not innocent. Then:

1. (Innocent factorization.) Every compact well-bracketed strategy on the interpretation of an Idealized Algol type is the composite of the cell strategy with a compact innocent well-bracketed strategy.
2. (Definability.) Every compact well-bracketed strategy on the interpretation of an Idealized Algol type is the denotation of a term.
3. (Full abstraction.) The model is sound and computationally adequate, and for closed terms $M, N$ of the same type, $M$ observationally approximates $N$ (every context of type $\mathsf{com}$ that makes $M$ terminate makes $N$ terminate) if and only if $[\![M]\!]$ is below $[\![N]\!]$ in the intrinsic preorder, which holds exactly when every complete play of $[\![M]\!]$ is a complete play of $[\![N]\!]$. In particular, observational equivalence coincides with equality of the sets of complete plays.

## Expansion

The state lives only in the cell strategy: a read can depend on a write made earlier in the play but outside the current view, so the strategy for a term with a local variable is not innocent. The factorization in part 1 isolates this dependence in one cell, leaving an innocent strategy that interacts with the cell through the write and read components of $\mathsf{var}$. Part 2 then reduces to definability of compact innocent well-bracketed strategies, proved as for PCF, with $\mathsf{mkvar}$ needed because Opponent in a variable game may behave as an arbitrary read–write pair rather than as a genuine storage cell; the innocent part is defined by a term of the functional fragment, and the cell is supplied by $\mathsf{new}$. Part 3 follows from soundness, adequacy and definability in the standard way, by separating terms with distinct compact approximants using a definable context, and the complete-play characterization of the intrinsic preorder is proved directly in the model.

Key unstated prerequisites needed before this node is ready for formalization:

- The syntax, typing and operational semantics of Idealized Algol with active expressions, $\mathsf{mkvar}$ and fixed points, and observational approximation.
- Games, plays, well-bracketed and innocent strategies, composition, and the cartesian closed category of well-bracketed strategies.
- The cell strategy and the interpretation of $\mathsf{var}$ and $\mathsf{new}$, with soundness and adequacy.
- The innocent factorization theorem, definability of compact innocent strategies, and the complete-play characterization of the intrinsic preorder.

## Depends on

- [Contextual approximation](../operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-approx.md)

## Proof depends on

- [Contextual approximation](../operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-approx.md)
- [Contextual approximation contains every approximately adequate context-closed family](../operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-approx-is-greatest.md)

## Sources

- S. Abramsky and G. McCusker, "Linearity, sharing and state: a fully abstract game semantics for Idealized Algol with active expressions", *Electronic Notes in Theoretical Computer Science* 3 (1996), 2–14, [https://doi.org/10.1016/S1571-0661(05)80398-6](https://doi.org/10.1016/S1571-0661(05)80398-6) (the game model with the cell strategy, the innocent factorization theorem, definability and full abstraction for Idealized Algol with active expressions); the full version appears in P. W. O'Hearn and R. D. Tennent (eds.), *Algol-like Languages*, vol. 2, Birkhäuser, 1997, beginning on p. 297.

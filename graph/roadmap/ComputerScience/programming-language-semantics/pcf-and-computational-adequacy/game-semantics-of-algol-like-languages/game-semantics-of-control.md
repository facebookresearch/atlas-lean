# Laird: a fully abstract game semantics of control

Well-bracketing is exactly the absence of first-class control: lifting that condition gives a fully abstract game model of a language with call/cc.

**Theorem (Laird, 1997).** Let $\mathcal{L}$ be the call-by-name functional language PCF extended with a first-class control operator typed by Peirce's law (equivalently with call/cc). Interpret types as arenas and terms as deterministic innocent strategies that are not required to be well bracketed, and quotient by the intrinsic equivalence. Then the model is sound and computationally adequate for $\mathcal{L}$, every compact strategy is definable, and the quotient model is fully abstract: two terms are observationally equivalent in $\mathcal{L}$ if and only if their strategies become equal in the quotient. For the control-free sublanguage the model restricts to the well-bracketed strategies, so bracketing characterizes the absence of control.

## Expansion

A formalization needs the game model without the bracketing condition, including the proof that composition preserves the remaining conditions, and the interpretation of the control operator as the strategy that answers an earlier pending question out of order.

Adequacy follows from the standard argument; definability for compact strategies is proved by decomposing a strategy into a finite sequence of moves and translating each into a term, with the non-bracketed answers requiring the control operator. Full abstraction is then the usual separation argument.

Key unstated prerequisites needed before this node is ready for formalization:

- Arenas, plays and innocent strategies without the well-bracketing condition, closed under composition.
- Interpretation of the control operator as a strategy answering a pending question out of order.
- Definability of compact non-bracketed strategies and the intrinsic quotient.

## Depends on

- [Computational adequacy for PCF](../adequacy.md)
- [Callcc has the type of Peirce's law](../../../type-systems-and-lambda-calculi/callcc-and-type-safety/peirce.md)

## Proof depends on

- [Computational adequacy for PCF](../adequacy.md)
- [Callcc has the type of Peirce's law](../../../type-systems-and-lambda-calculi/callcc-and-type-safety/peirce.md)
- [Contextual approximation contains every approximately adequate context-closed family](../operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-approx-is-greatest.md)

## Sources

- J. Laird, "Full abstraction for functional languages with control", Proceedings of the 12th Annual IEEE Symposium on Logic in Computer Science (LICS 1997), 1997, 58–67, [https://doi.org/10.1109/LICS.1997.614931](https://doi.org/10.1109/LICS.1997.614931) (main theorem — full abstraction of the non-bracketed game model).

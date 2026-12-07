# Satisfaction is winning the binder-stack model-checking game

Let $M$ be a Kripke model, $\rho$ an environment, $\varphi$ a closed modal μ-calculus formula, and $w$ a world. Then $w$ satisfies $\varphi$ in $M$ under $\rho$ if and only if Verifier has a winning strategy from $(\varphi,w,[])$ in the binder-stack model-checking game with the least recurring binder priority deciding infinite play. The strategy depends only on the current position, which includes the stack. The set of worlds need not be finite and the relation need not be serial.

## Depends on

- [Kripke model](../kripke-semantics/kripke-model.md)
- [Formulas of the modal μ-calculus](../modal-calculus/mu-formula.md)
- [Closed modal μ-calculus formula](../modal-calculus/closed.md)
- [Satisfaction in the modal μ-calculus](../modal-calculus/sat.md)
- [Position of the μ-calculus model-checking game](game-position.md)
- [Priority of a game position](prio.md)
- [Parity winning condition](parity-win.md)
- [Verifier has a winning strategy](verifier-wins.md)

## Expansion

Bradfield and Stirling reduce the game theorem to the two directions of the fundamental semantic theorem in §3.6. State the following proof prerequisites from that section:

- The definition of a well-founded pre-model: a locally consistent annotation with a choice function whose infinite dependency trails have a greatest-fixpoint variable as their outermost infinitely recurring variable (p. 10).
- Soundness of well-founded pre-models (Theorem 3.1, p. 10): every annotated subformula holds at its annotated state.
- The converse (Theorem 3.2, pp. 10–11): satisfaction yields a locally consistent annotation and a choice function making a well-founded pre-model. Its signature construction uses ordinal approximants, not just the finite-state approximants.

## Sources

- J. Bradfield and C. Stirling, [*Modal μ-calculi*](https://www.julianbradfield.org/Research/MLH-bradstir.pdf), *Handbook of Modal Logic*, Elsevier, 2007, §4.4, Theorem 4.6 (author copy, pp. 15–16): positional correctness, the outermost recurring variable rule, and the terminal rule for a modality with no successor. Theorem 4.6 refers back to §3.6, Theorems 3.1–3.2 (pp. 10–11).

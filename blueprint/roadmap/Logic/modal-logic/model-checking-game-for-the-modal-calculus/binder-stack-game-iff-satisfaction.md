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

## Proof depends on

- [The binder-stack and substitution games have the same positional winner](binder-stack-and-substitution-games.md)
- [Satisfaction is winning the substitution model-checking game](substitution-game-iff-satisfaction.md)

## Sources

- J. Bradfield and C. Stirling, [*Modal μ-calculi*](https://www.julianbradfield.org/Research/MLH-bradstir.pdf), *Handbook of Modal Logic*, Elsevier, 2007, §4.4, Theorem 4.6 (author copy, pp. 15–16): subformula game with an outermost recurring variable and a positional winning strategy.
- J. Bradfield and I. Walukiewicz, [*The mu-calculus and model checking*](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf), *Handbook of Model Checking*, Springer, 2018, §2.3.2, Theorem 6 (author copy, pp. 14–17): satisfaction and winning in the substitution presentation.

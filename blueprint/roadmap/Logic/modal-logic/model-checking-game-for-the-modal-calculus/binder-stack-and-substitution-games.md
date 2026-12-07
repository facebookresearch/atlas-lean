# The binder-stack and substitution games have the same positional winner

Let $M$ be a Kripke model and $\varphi$ a closed modal μ-calculus formula. For every world $w$, the same player has a positional winning strategy in the binder-stack game from $(\varphi,w,[])$ in any environment as in the substitution game from $(w,\varphi)$. The former game uses the least recurring binder priority; the latter uses the greatest recurring nesting-depth priority.

## Depends on

- [Position of the μ-calculus model-checking game](game-position.md)
- [Moves of the μ-calculus model-checking game](move.md)
- [Owner of a game position](owner.md)
- [Winner at a terminal position](terminal-win.md)
- [Priority of a game position](prio.md)
- [Parity winning condition](parity-win.md)
- [The substitution model-checking game](substitution-model-checking-game.md)
- [Positional strategy in a parity game](../../../TheoryOfComputation/omega-automata-and-games/parity-games/positional-strategy.md)

## Proof depends on

- [Parity games on arbitrary arenas are positionally determined](../../../TheoryOfComputation/omega-automata-and-games/muller-rabin-and-streett-games/parity-games-on-arbitrary-arenas-are-positionally-determined.md)

## Sources

- J. Bradfield and C. Stirling, [*Modal μ-calculi*](https://www.julianbradfield.org/Research/MLH-bradstir.pdf), *Handbook of Modal Logic*, Elsevier, 2007, §4.4, Theorem 4.6 (author copy, pp. 15–16): subformula positions, terminal outcomes, the outermost recurring variable rule, and positional correctness.
- J. Bradfield and I. Walukiewicz, [*The mu-calculus and model checking*](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf), *Handbook of Model Checking*, Springer, 2018, §2.2, Definition 1 and Fact 4 (author copy, pp. 9–10), and §2.3, Theorems 5–6 (pp. 13–17): the binder-dependency order, unfolding, positional determinacy and correctness of the substitution game with alternation-depth ranks.
- M. Hofmann and H. Rueß, [*Certification for μ calculus with winning strategies*](https://arxiv.org/abs/1401.1693), arXiv:1401.1693, §2, pp. 2–3, Lemma 1 (strict decrease of the substitution depth along a dependency); §3, pp. 4–5, Theorem 1 (finite-priority positional determinacy); §3.2, p. 7 (substitution game).

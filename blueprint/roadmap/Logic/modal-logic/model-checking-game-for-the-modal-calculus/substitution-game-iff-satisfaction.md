# Satisfaction is winning the substitution model-checking game

Let $M$ be a Kripke model with possibly infinitely many worlds and no seriality assumption, and let $\varphi$ be a closed modal μ-calculus formula. A world $w$ satisfies $\varphi$ in $M$ under an environment $\rho$ if and only if Verifier has a positional winning strategy from $(w,\varphi)$ in the substitution game with max parity.

## Depends on

- [The substitution model-checking game](substitution-model-checking-game.md)
- [Satisfaction in the modal μ-calculus](../modal-calculus/sat.md)
- [Positional strategy in a parity game](../../../TheoryOfComputation/omega-automata-and-games/parity-games/positional-strategy.md)

## Proof depends on

- [The μ formula denotes the least fixed point](../modal-calculus/sat-mu-eq-lfp.md)
- [The ν unfolding](../modal-calculus/sat-nu-unfold.md)
- [Duality](../modal-calculus/sat-neg.md)
- [The binder-stack and substitution games have the same positional winner](binder-stack-and-substitution-games.md)
- [Parity games on arbitrary arenas are positionally determined](../../../TheoryOfComputation/omega-automata-and-games/muller-rabin-and-streett-games/parity-games-on-arbitrary-arenas-are-positionally-determined.md)

## Proof

In the induction of Hofmann–Rueß, free variables in a fixpoint body are tested against the current environment at terminal positions. For a least fixpoint, take the set of worlds where Verifier wins the fixpoint game. The induction shows this set is a pre-fixed point: a winning body strategy either wins without returning to the binder or reaches a world already in the set. For a greatest fixpoint, use its denotation as the value of its bound variable in the body and restart whenever the play returns to the binder. If there are infinitely many returns, the depth argument in the winner correspondence gives an even greatest recurring priority. This argument also works in a body with other free variables, since reaching one of them ends play and capture avoidance keeps them free on substitution. The Boolean and modal cases follow the move rules; in particular, a box without a successor is true, and a diamond without one is false. The converse follows by duality: the dual switches choices and terminal winners, and swaps the kind of the binder that decides an infinite play without changing its depth. Positional determinacy gives a positional strategy for the winner.

## Sources

- J. Bradfield and I. Walukiewicz, [*The mu-calculus and model checking*](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf), *Handbook of Model Checking*, Springer, 2018, §2.3.1, Theorem 5, and §2.3.2, Theorem 6 (author copy, pp. 13–17): determinacy and correctness for arbitrary transition systems in the substitution presentation with alternation-depth ranks.
- M. Hofmann and H. Rueß, [*Certification for μ calculus with winning strategies*](https://arxiv.org/abs/1401.1693), arXiv:1401.1693, §3.2, Theorem 2 and Corollary 1, pp. 8–9 (the nesting-depth version with total accessibility), and §2, Lemmas 1–2, pp. 3–4 (nesting depth and semantic duality).
- M. Hofmann, C. Neukirchen and H. Rueß, [*Certification for μ-calculus with winning strategies*](https://spinroot.com/spin/symposia/ws16/SPIN_2016_paper_21.pdf), *Model Checking Software*, SPIN 2016, §3.2, Theorem 2 and Corollary 1 (author copy, pp. 9–12): the fixpoint induction and its converse in the ordered-equation presentation.

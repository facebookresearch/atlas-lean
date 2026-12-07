# The substitution model-checking game for a closed μ-calculus formula

Fix a Kripke model $M=(W,R,V)$ and a closed modal μ-calculus formula $\varphi$. From an initial world $w$, the substitution game starts at $(w,\varphi)$. Positions are pairs $(v,\psi)$ of a world and a closed formula, taken up to renaming bound variables; use only positions reachable from the start. Verifier chooses a disjunct or a diamond successor, and Refuter chooses a conjunct or a box successor. At $(v,QX.\theta)$ for $Q\in\{\mu,\nu\}$ the only move is to $(v,\theta[X:=QX.\theta])$, using capture-avoiding substitution.

Literals and truth constants are terminal: Verifier wins exactly when they are true at the current world. At a diamond or box with no successor, the player to move loses. Give each terminal position only a self-loop, with priority $0$ if Verifier wins there and $1$ otherwise.

For a binder $B=QX.\theta$, let $d(B)$ be one plus the maximum of $d(C)$ over binder occurrences $C$ inside $\theta$ in which $X$ occurs free, with empty maximum $0$. At a position headed by $B$, the priority is $2d(B)+1$ for $Q=\mu$ and $2d(B)$ for $Q=\nu$. Nonterminal positions not headed by a binder have priority $0$. Verifier wins an infinite play when the **largest** priority occurring infinitely often is even.

## Depends on

- [Kripke model](../kripke-semantics/kripke-model.md)
- [Formulas of the modal μ-calculus](../modal-calculus/mu-formula.md)
- [Closed modal μ-calculus formula](../modal-calculus/closed.md)
- [Parity game](../../../TheoryOfComputation/omega-automata-and-games/parity-games/parity-game.md)

## Sources

- J. Bradfield and I. Walukiewicz, [*The mu-calculus and model checking*](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf), *Handbook of Model Checking*, Springer, 2018, §2.3.1 and §2.3.2, Figure 4 (author copy, pp. 13–15): substitution moves, terminal and stuck positions, and the max-parity convention. The source gives an alternation-depth numbering.
- M. Hofmann and H. Rueß, [*Certification for μ calculus with winning strategies*](https://arxiv.org/abs/1401.1693), arXiv:1401.1693, §2, pp. 2–3 (nesting depth and Lemma 1), §3.2, p. 7 (the nesting-depth numbering in the substitution presentation). This presentation assumes total accessibility; the stuck-position rule above follows Bradfield and Walukiewicz.

# The binder-stack and substitution games have the same positional winner

Let $M$ be a Kripke model and $\varphi$ a closed modal μ-calculus formula. For every world $w$, the same player has a positional winning strategy in the binder-stack game from $(\varphi,w,[])$ as in the substitution game from $(w,\varphi)$. The stack game may use any environment: every variable reached from this start is bound by the stack. The former game uses the least recurring binder priority; the latter uses the greatest recurring nesting-depth priority. The claim is about winning from the indicated starts, not an isomorphism of the arenas.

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

## Proof

Along a play of the stack game, track the current subformula occurrence of $\varphi$. The stack lists its syntactically enclosing binders, innermost first: descent through a binder pushes it, and a variable jump restores its binder's enclosing stack. Close the current subformula by substituting those binders, themselves closed with respect to their enclosing binders, for its external variables. A jump from a variable to its binder has the same closed formula on both sides, so erase just that forced step. Binder descent becomes one substitution unfolding. At Boolean and modal positions, each legal choice projects to a legal choice in the substitution game and every such choice has a preimage. The terminal winners also agree, with a terminal self-loop representing the end of play. In particular, reachable substitution positions use only closures of occurrences in the initial finite syntax tree, so the priorities have finite range even if $W$ is infinite.

An infinite stack play must jump to binders infinitely often: without jumps all moves descend through the finite syntax tree. Choose a binder $B$ of minimum syntactic depth among those jumped to infinitely often. After a sufficiently late jump to $B$, play cannot leave its subtree: leaving would require jumping to a strict ancestor, and all such jumps occur only finitely often. Since $B$ is visited infinitely often and every other binder visited after this prefix is deeper, the least recurring stack priority has the parity of $B$.

In each subsequent excursion from $B$ back to $B$, any inner binder $C$ visited before the return must be left by a jump to a strict ancestor $C'$, whose variable is free in $C$. Repeatedly taking the first exit from these enclosing subtrees gives a chain ending at $B$. The defining inequality $d(C)<d(C')$ at each link shows that all these inner binders have lower substitution priority than $B$. Closing an occurrence substitutes only closed formulas for other variables; it does not change the paths to occurrences of its own bound variable or the depths used on those paths. Therefore the largest recurring substitution priority also has the parity of $B$.

Pull back a positional winning strategy for the substitution game by choosing a preimage of its move at each reachable choice position, taking forced moves in the stack game as required. Any consistent stack play projects to a play with the same winner. Choices outside the reachable arena can be filled in arbitrarily wherever a legal move exists. Positional determinacy of the totalized substitution arena supplies one such strategy at the start, and the opposing player cannot also have a winning strategy in the stack game since opposing strategies played against each other produce a play with only one winner.

## Sources

- J. Bradfield and C. Stirling, [*Modal μ-calculi*](https://www.julianbradfield.org/Research/MLH-bradstir.pdf), *Handbook of Modal Logic*, Elsevier, 2007, §4.4, author copy pp. 15–16: subformula positions, terminal outcomes, and the outermost recurring variable rule.
- J. Bradfield and I. Walukiewicz, [*The mu-calculus and model checking*](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf), *Handbook of Model Checking*, Springer, 2018, Definition 1, Fact 4, Theorem 5 and §2.3.2 (author copy, pp. 9–10, 14–17): dependency order, unfolding, positional determinacy, and the verification game.
- M. Hofmann and H. Rueß, [*Certification for μ calculus with winning strategies*](https://arxiv.org/abs/1401.1693), arXiv:1401.1693, §2, pp. 2–3, Lemma 1 (strict decrease of the substitution depth along a dependency); §3, pp. 4–5, Theorem 1 (finite-priority positional determinacy); §3.2, p. 7 (substitution game).

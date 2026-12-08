# Rewrite games

A *rewrite game* over a finite alphabet $A$ is a finite list $R$ of [rewriting rules](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/string-rewriting-systems/rule.md) $u \to v$ on $A^*$ whose [one-step rewriting](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/string-rewriting-systems/step.md) relation terminates: no infinite chain of rule applications starts from any word. Both players move by the same one-step rewrite relation on words.

## Remarks

A rule applies to a word $w = xuy$ with $x, y \in A^*$ and yields $xvy$. In the source, a rewrite game is played on words: from a position $w$ the moves lead to the words obtained from $w$ by one rule application; two players alternate moves from a starting word, and a player facing a word to which no rule applies (a *final position*) cannot move and loses (normal play). Rewrite games are impartial. A position is an N-position if the player to move has a winning strategy and a [P-position](../sprague-grundy-theorem/is-p.md) otherwise.

The game is *strongly terminating* if $|u| > |v|$ for every rule $u \to v$ of $R$. Then every position has finitely many moves and the length of the word strictly decreases along moves, so the game from any starting word is an [impartial game](../sprague-grundy-theorem/impartial-game.md) with rank the word length. For example, the octal game 0.37 is the strongly terminating rewrite game over $\{a, b\}$ with rules $a \to \varepsilon$, $aa \to \varepsilon$ and $aa \to b$, a position with piles of $n_1, \dots, n_r$ tokens being the word $b a^{n_1} b \cdots b a^{n_r} b$ (Example 1 of the source); the taking-and-merging games over $\{a, b\}$, whose rules all have the form $a^k \to \varepsilon$ or $b^k \to \varepsilon$ (removing a block can merge the blocks on either side), are rewrite games too.

## Expansion

Rewrite games were introduced by Waldmann; the source fixes the conventions above (Section 1) and the notion of strong termination (Definition 22).

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 1 (definition of rewrite games, Example 1) and Definition 22.
- J. Waldmann, "Rewrite games", in *Rewriting Techniques and Applications (RTA 2002)*, LNCS 2378, pp. 144–158, Springer, 2002, cited by the source for the definition (not read here).

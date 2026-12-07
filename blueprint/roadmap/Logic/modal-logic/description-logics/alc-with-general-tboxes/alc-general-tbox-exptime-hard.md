# Reducing the Boolean formula game to general-TBox ALC satisfiability

There is a [polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md) from [Player 2 winning the Boolean formula game](boolean-formula-game-dec.md) to concept satisfiability with respect to finite general ALC TBoxes. The reduction uses just one role and queries a single atomic concept.

**Construction.** Let the game have target formula $\varphi$, initial assignment $v_0$, and variable partition $\Gamma_1,\Gamma_2$. Use a concept name $P_i$ for each variable $p_i$, a name $F_i$ to mark that $p_i$ was flipped on the move *into* a state, names $S_1,S_2$ to identify whose turn it is, a root name $I$, and a role $r$ for moves. Write $F_{\mathrm{skip}}$ for $\bigsqcap_i\neg F_i$. The query is $I$, and the inclusions enforce:

- Every $I$-element is an $S_1$-element with the $P_i$ values prescribed by $v_0$.
- At an $S_1$-element require an $r$-successor labelled $F_{\mathrm{skip}}$ and, for each $p_i\in\Gamma_1$, an $r$-successor labelled $F_i$. At an $S_2$-element require an $r$-successor labelled $F_{\mathrm{skip}}$ or one labelled $F_i$ for some $p_i\in\Gamma_2$. These are existential requirements, not bounds on the total number of successors.
- Require $\top\sqsubseteq\neg(F_i\sqcap F_j)$ for distinct $i,j$. For every $r$-edge and each $i$, the target has the opposite $P_i$ value from the source if it satisfies $F_i$, and the same value otherwise. For example, the positive-to-negative case is $P_i\sqsubseteq\forall r.(F_i\to\neg P_i)$, using implication as a Boolean abbreviation.
- Require $S_1\sqsubseteq\forall r.S_2$, $S_2\sqsubseteq\forall r.S_1$ and $S_1\sqsubseteq\neg S_2$. Require $\top\sqsubseteq\neg\varphi^\sharp$ where $\varphi^\sharp$ is the Boolean concept obtained by reading each $p_i$ as $P_i$.

**Proof idea.** A winning strategy gives an interpretation on its tree of plays: role edges are moves and each node has the assignment, turn and incoming flip specified by the play. In the other direction start at a witness for $I$. At Player 1's turn retain a witness for each legal move; at Player 2's turn retain a witness for one permitted move. Read the resulting tree of play prefixes using the $P_i$ values. Every retained edge makes the chosen move and the target formula is false at every node, so this is a winning strategy for Player 2.

## Depends on

- [Concept Satisfiable](../../alc-description-logic/concept-satisfiable.md)
- [TBox](../../alc-description-logic/tbox.md)
- [The Boolean formula game decision problem](boolean-formula-game-dec.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Models TBox](../../alc-description-logic/models-tbox.md)
- [ALC interpretation](../../alc-description-logic/interpretation.md)

## Expansion

Check the winning-strategy reduction against the published textbook's general-TBox lower-bound proof, including the exact conditions on legal successors at each player's turn. Separate the encoding and the extraction of a strategy from a model if needed for formalization.

## Sources

- F. Baader, I. Horrocks, C. Lutz and U. Sattler, *Description Logics: A Textbook*, Oxford-hosted author draft, <https://www.cs.ox.ac.uk/people/ian.horrocks/dlbook/main.pdf>, §6.1.2 (pp. 69–71), including Lemma 6.7, presents the strategy-tree reduction. The [published Chapter 5 summary](https://doi.org/10.1017/9781139025355.005) states the EXPTIME-completeness result but does not give the construction.
- U. Sattler and T. Schneider, “Description Logics: a Nice Family of Logics — Complexity, Part 2”, ESSLLI, 18 August 2016, [19 January 2025 archive snapshot](https://web.archive.org/web/20250119073711/https://esslli2016.unibz.it/wp-content/uploads/2015/10/Day4a-Complexity.pdf), slides 26–33 (supplementary: inclusions 1–8 and the strategy-tree equivalence).

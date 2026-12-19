# Complete plays of a call-by-value strategy

In the game model of RML, the prearena for a typing judgment specifies which moves are initial, which moves can justify later moves, and which are questions or answers by the program (Player) or by its environment (Opponent). An initial move is an Opponent question. A play begins with an initial move, and each later move points to an earlier move enabling it. The two participants alternate, an answer closes the most recent open question, and a noninitial move must point to a justifier in the moving participant's view.

A strategy describes Player's replies: it is a nonempty set of even-length plays closed under even-length prefixes, with at most one reply to any given odd-length history. For a strategy $\sigma$ on such a prearena, $\operatorname{comp}(\sigma)$ is the set of its plays in which **every question has been answered**. The justification pointers are part of the plays being compared. Completeness does not require maximality: a complete play can have an extension in the strategy.

## Depends on

None (the definition takes a prearena and a strategy on it as given).

## Proof depends on

None (definition).

## Sources

- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), FoSSaCS 2015, Section 2, “Game Semantics”, pp. 252–253, especially the definitions following Figure 3.
- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 3, definition of a strategy.

# Week 12: Classifying potential games

In some games all players' incentives are summarized by one function on profiles, a potential. How strongly the potential tracks the incentives gives three classes: exact, ordinal and generalized ordinal. This unit defines them, tests membership with closed paths, and shows by examples that the classes are different, with ties as the source of the differences.

## Learning objectives

After this unit you can:

1. define exact, ordinal and generalized ordinal potentials in utility form and in cost form, negating utilities and potential together;
2. compute path integrals along unilateral paths and use the four-cycle test to decide whether a finite game has an exact potential;
3. prove the four-cycle criterion, first for two players and then for any finite number of players;
4. state and prove the finite characterization of ordinal potential games by weak improvement cycles;
5. separate the classes with examples that involve ties.

## Prerequisites

- Week 1: unilateral deviations.
- Telescoping sums; finite sets and counting.

## Lesson

### Three kinds of potential

A **unilateral pair** is two profiles $s$ and $s' = (b, s_{-i})$ that differ only in player $i$'s action. A function $\Phi$ on profiles is (Monderer and Shapley, §2, (2.1)–(2.3))

- an **exact potential** if $u_i(s') - u_i(s) = \Phi(s') - \Phi(s)$ for every unilateral pair, $i$ being the player who moves;
- an **ordinal potential** if $u_i(s') - u_i(s) > 0 \iff \Phi(s') - \Phi(s) > 0$ for every unilateral pair;
- a **generalized ordinal potential** if $u_i(s') - u_i(s) > 0 \Rightarrow \Phi(s') - \Phi(s) > 0$ for every unilateral pair.

Exact implies ordinal implies generalized ordinal. An ordinal potential preserves ties: applying the definition in both directions, $u_i(s') = u_i(s)$ forces $\Phi(s') = \Phi(s)$. A generalized ordinal potential need not.

**Cost form.** With $c_i = -u_i$, use $\Psi = -\Phi$: an exact potential for utilities, negated, is an exact potential for costs, and improvements lower both cost and $\Psi$. Negate utilities and potential together; negating one alone reverses the direction of every comparison.

### Path integrals and the four-cycle test

A **unilateral path** is a sequence of profiles in which consecutive profiles form unilateral pairs. Its **path integral** $I(\gamma)$ is the sum over steps of the mover's utility change. If $\Phi$ is an exact potential, $I(\gamma) = \Phi(\text{end}) - \Phi(\text{start})$ by telescoping, so $I(\gamma) = 0$ for every closed path.

**Theorem (four-cycle criterion).** A game with finitely many players and arbitrary nonempty action sets has an exact potential if and only if every two-player rectangle has zero four-corner sum. Fix distinct players $i,j$ and hold the others' actions fixed. For actions $a,a'\in A_i$ and $b,b'\in A_j$, follow the corners
$(a,b)\to(a',b)\to(a',b')\to(a,b')\to(a,b)$, summing the utility changes of $i,j,i,j$, respectively. If $a\ne a'$ and $b\ne b'$, this is the integral of a genuine four-step unilateral path. If either action stays the same, some corners coincide and the sum is zero by cancellation. (Monderer and Shapley, Corollary 2.9.)

*Proof for two players.* Necessity is telescoping. For sufficiency fix $(a_0, b_0)$ and define

$$\Phi(a, b) = \big[u_1(a, b_0) - u_1(a_0, b_0)\big] + \big[u_2(a, b) - u_2(a, b_0)\big],$$

the integral along the path that first moves player 1 to $a$, then player 2 to $b$. For a move of player 2 from $b$ to $b'$ the first bracket is unchanged and the second changes by $u_2(a, b') - u_2(a, b)$, as required. For a move of player 1 from $a$ to $a'$:
$\Phi(a', b) - \Phi(a, b) = u_1(a', b_0) - u_1(a, b_0) + u_2(a', b) - u_2(a', b_0) - u_2(a, b) + u_2(a, b_0)$.
The four-cycle $(a, b_0) \to (a', b_0) \to (a', b) \to (a, b) \to (a, b_0)$ has integral
$[u_1(a', b_0) - u_1(a, b_0)] + [u_2(a', b) - u_2(a', b_0)] + [u_1(a, b) - u_1(a', b)] + [u_2(a, b_0) - u_2(a, b)] = 0$,
which rearranges to $\Phi(a', b) - \Phi(a, b) = u_1(a', b) - u_1(a, b)$.

*Any finite number of players.* Fix a base profile $o$ and an order of the players. To define $\Phi(s)$, start at $o$, set each player's coordinate to its value at $s$ in that order, and sum the movers' utility changes. Swapping adjacent moves by distinct players changes the sum by the integral around the corresponding four-corner rectangle, which is zero. Any order can be obtained by adjacent swaps, so all give the same $\Phi(s)$. For a deviation from $s$ to $s'=(a'_i,s_{-i})$, use an order with player $i$ last. The two paths agree up to the last move, so subtracting their integrals gives exactly $u_i(s')-u_i(s)$. This proves sufficiency for all unilateral deviations; necessity was telescoping. Only the **player set** needs to be finite: choosing and changing one action does not require the action set to be finite. This is the rectangle argument of Monderer and Shapley, Theorem 2.8 and Corollary 2.9 (Appendix B, (B.4)). ∎

An equivalent description: a game has an exact potential iff each $u_i$ is a common function $P$ plus a term $d_i$ that does not depend on player $i$'s own action (a coordination game plus a dummy game).

### Ordinal potentials and weak improvement cycles

A **weak improvement cycle** is a closed unilateral path in which every step weakly improves the mover's utility and at least one step strictly improves it.

**Theorem (finite ordinal characterization).** A finite game has an ordinal potential iff it has no weak improvement cycle. (Voorneveld and Norde 1997; Tilburg FEW 734 (1996), §4, Theorem 4.1, stated there for a countable **space of profiles**; we use the finite case.)

*Proof.* Necessity: along a weak step, $u_i(s') \ge u_i(s)$ means "not $u_i(s) > u_i(s')$", so by the ordinal property "not $\Phi(s) > \Phi(s')$", i.e. $\Phi(s') \ge \Phi(s)$; along a strict step $\Phi$ strictly increases. Around a cycle with a strict step, $\Phi$ would strictly increase back to its starting value: impossible.
Sufficiency: write $x \preceq y$ if a path of weak improvements leads from $x$ to $y$ (the empty path included), and $x \prec y$ if $x \preceq y$ but not $y \preceq x$. Define $\Phi(x) = |\{z : z \prec x\}|$. For a unilateral pair with $u_i(y) > u_i(x)$: $x \preceq y$, and $y \preceq x$ would close a weak improvement cycle through a strict step, so $x \prec y$. If $z \prec x$ then $z \preceq y$, and $y \preceq z$ would give $x \preceq z$; so $z \prec y$. Thus $\{z : z \prec x\}\cup\{x\}\subseteq\{z : z\prec y\}$, and $x\not\prec x$ by definition. The finite set counted at $y$ is strictly larger, so $\Phi(y)>\Phi(x)$. For a tie $u_i(y) = u_i(x)$ the step is a weak improvement both ways, so $x \preceq y \preceq x$, the two sets coincide and $\Phi(y) = \Phi(x)$. Every unilateral pair is a strict improvement one way or a tie, so $\Phi$ is an ordinal potential. ∎

The finite rank function used here does not extend as it stands to uncountable strategy sets; Voorneveld and Norde need an extra order condition there, and this course stays with finite games.

### Generalized ordinal potentials and strict acyclicity

A **strict improvement cycle** is a closed unilateral path in which every step strictly improves the mover. A finite game has a generalized ordinal potential iff it has no strict improvement cycle (Monderer and Shapley, Lemma 2.5, together with week 13). Since a strict cycle is a weak one, every ordinal potential game is strictly acyclic. The converse fails because of ties (exercise C2). Without ties the converse holds: in a finite game with no unilateral ties, strict acyclicity gives an ordinal potential, since then every unilateral pair of distinct profiles is a strict improvement in one direction.

## Worked example: two four-cycles

Prisoner's dilemma (week 1), cycle (C, C) → (D, C) → (D, D) → (C, D) → (C, C): row moves $+1$ ($3 \to 4$), column moves $+1$ ($0 \to 1$), row moves $-1$ ($1 \to 0$), column moves $-1$ ($4 \to 3$). Integral 0; with only one four-cycle up to orientation in a 2 × 2 game, the prisoner's dilemma has an exact potential. By the formula, with base (C, C): $\Phi(C, C) = 0$, $\Phi(D, C) = 1$, $\Phi(C, D) = 1$, $\Phi(D, D) = 2$.

Matching pennies, cycle (H, H) → (T, H) → (T, T) → (H, T) → (H, H): row $-2$, column $-2$, row $-2$, column $-2$. Integral $-8 \ne 0$: no exact potential. The reverse cycle is a strict improvement cycle (each step $+2$), so there is not even a generalized ordinal potential.

## Exercises

**A1.** Check the potential $\Phi$ found for the prisoner's dilemma on all four unilateral pairs.

**A2.** Write the cost-form potential $\Psi$ for the prisoner's dilemma and check one unilateral pair in cost form.

**B1.** Row's utility $\begin{pmatrix} 2 & 1 \\ 0 & 0 \end{pmatrix}$ (rows T, B; columns L, R), column's utility 0 everywhere. Show that the game has an ordinal potential but no exact potential.

**B2.** Compute the four-cycle integral in B1 and confirm the conclusion.

**B3.** Show that every game with a common payoff $u_1 = u_2 = P$ has $P$ as an exact potential.

**C1.** Prove the decomposition: $u_i = P + d_i$ with $d_i$ independent of player $i$'s own action implies that $P$ is an exact potential; and conversely an exact potential $\Phi$ gives $d_i = u_i - \Phi$ independent of $i$'s action.

**C2.** Row's utility $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, column's utility 0 everywhere. Show that the game has a generalized ordinal potential and no strict improvement cycle, but has a weak improvement cycle and therefore no ordinal potential.

## Solutions

**A1.** Row moves: C → D at column C changes $u_1$ by $4 - 3 = 1$ and $\Phi$ by $1 - 0 = 1$; at column D, $1 - 0 = 1$ and $2 - 1 = 1$. Column moves: C → D at row C changes $u_2$ by $4 - 3 = 1$ and $\Phi$ by $1 - 0 = 1$; at row D, $1 - 0 = 1$ and $2 - 1 = 1$.

**A2.** $\Psi = -\Phi$: $\Psi(C, C) = 0$, $\Psi(D, C) = -1$, $\Psi(C, D) = -1$, $\Psi(D, D) = -2$. Row's move from (C, C) to (D, C): cost changes from $-3$ to $-4$, by $-1$, and $\Psi$ by $-1$.

**B1.** Ordinal: $\Phi = 1$ on row T and 0 on row B. Row moves T → B lower $u_1$ (by 2 or by 1) and lower $\Phi$; B → T raise both. Column moves are ties and $\Phi$ is constant along rows. Not exact: an exact $\Phi$ must be constant along each row (column's moves are ties), so $\Phi(T, L) - \Phi(B, L) = \Phi(T, R) - \Phi(B, R)$, while exactness needs these to be $2$ and $1$.

**B2.** (T, L) → (B, L): $-2$; (B, L) → (B, R): 0; (B, R) → (T, R): $+1$; (T, R) → (T, L): 0. Integral $-1 \ne 0$, so no exact potential.

**B3.** For a move of player $i$, $u_i(s') - u_i(s) = P(s') - P(s)$ by definition.

**C1.** If $u_i = P + d_i$ and $d_i(b, s_{-i}) = d_i(s)$, then $u_i(b, s_{-i}) - u_i(s) = P(b, s_{-i}) - P(s)$. Conversely, with exact $\Phi$ put $d_i = u_i - \Phi$; for a move of player $i$, $d_i$ changes by $(u_i(s') - u_i(s)) - (\Phi(s') - \Phi(s)) = 0$.

**C2.** The only strict improvement is row's move (B, L) → (T, L) ($0 \to 1$); its reverse is strictly worse, and every other unilateral move is a tie. So $\Phi = 1$ at (T, L) and 0 elsewhere is a generalized ordinal potential, and no closed path consists of strict improvements only. The closed path (B, L) → (T, L) → (T, R) → (B, R) → (B, L) has steps: row $+1$ (strict), column 0, row 0, column 0: a weak improvement cycle. By the theorem there is no ordinal potential. Directly: an ordinal potential must be constant along the ties, i.e. along both rows (column's moves) and along column R (row's moves), so all four values are equal, but it must also satisfy $\Phi(T, L) > \Phi(B, L)$.

## Sources

- Dov Monderer and Lloyd S. Shapley, *Games and Economic Behavior* 14 (1996), §2, definitions (2.1)–(2.3), Lemma 2.5, Theorem 2.8, Corollary 2.9, and Appendix B, (B.4).
- Mark Voorneveld and Henk Norde, *Games and Economic Behavior* 19 (1997), 235–242; Tilburg FEW Research Memorandum 734 (1996), §4, Theorem 4.1 (countable case), specialized to finite games.

## Library pointers

- [Potential games](../potential-games/README.md): [exact potential](../potential-games/is-exact-potential.md), [ordinal potential](../potential-games/is-ordinal-potential.md), [generalized ordinal potential](../potential-games/is-generalized-ordinal-potential.md), [path integral](../potential-games/path-integral.md), [ordinal comparisons on unilateral pairs](../potential-games/is-ordinal-potential-iff-forall-eq-off.md).
- [Characterizations of potential games](../potential-games/potential-game-characterizations/README.md): [the Monderer–Shapley cycle characterization](../potential-games/potential-game-characterizations/monderer-shapley-cycle-characterization-of-exact-potential-games.md), [sums of coordination and dummy games](../potential-games/potential-game-characterizations/exact-potential-games-are-sums-of-coordination-and-dummy-games.md), [ordinal, generalized ordinal and weighted potentials](../potential-games/potential-game-characterizations/ordinal-generalized-ordinal-and-weighted-potentials.md), [the tie-free case](../potential-games/potential-game-characterizations/a-tie-free-finite-game-with-the-finite-improvement-property-has-an-ordinal-poten.md).
- Lean names: `MathlibExt.GameTheory.PotentialGame.IsExactPotential`, `MathlibExt.GameTheory.PotentialGame.IsOrdinalPotential` and `MathlibExt.GameTheory.PotentialGame.IsGeneralizedOrdinalPotential` (all in cost form), [`MathlibExt.GameTheory.PotentialGame.exists_exactPotential_iff_coordination_add_dummy`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/PotentialDecomposition.lean#L43), `MathlibExt.GameTheory.UnilateralPath.pathIntegral`.

- [`exists_isExactPotential_iff_rectangleCondition`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ExactPotentialRectangle.lean#L232), [`rectangleCondition_iff_pathIntegral`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ExactPotentialRectangle.lean#L143).

- [`exists_isOrdinalPotential_iff_hasNoWeakImprovementCycle`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/OrdinalPotentialCycles.lean#L250), [`exists_isGeneralizedOrdinalPotential_iff_hasFIP`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/OrdinalPotentialCycles.lean#L301).

# Week 3: Iterated deletion of dominated actions

If no one plays a strictly dominated action, and everyone knows this, more actions become dominated in the game that remains. This unit defines deletion schedules precisely, proves that strict deletion always leaves a nonempty game after a bounded number of rounds, and shows that weak deletion, unlike strict deletion, can depend on the order.

## Learning objectives

After this unit you can:

1. define a deletion step in a restricted game, and one-at-a-time, simultaneous (all at once) and arbitrary batch schedules;
2. prove that strict deletion never empties a player's action set and terminates within $\sum_i (|A_i| - 1)$ rounds;
3. state that all terminal strict-deletion schedules end at the same restricted game (completed in week 9 through week 4);
4. compute iterated deletion in examples where pure dominators stall and mixtures are needed;
5. give examples where weak deletion depends on the order.

## Prerequisites

- Week 2: strict and weak dominance by mixtures in a restricted game; the requirement that a dominator be supported on surviving own actions.
- For the schedule-independence theorem only: week 4 (rationalizability) and week 9 (minimax theorem).

## Lesson

### Restricted games and deletion steps

A **restricted game** is a family $X = (X_i)_{i \in N}$ of nonempty subsets $X_i \subseteq A_i$, with the original utilities restricted to $X_{-i}$ and $X_i$. Action $a \in X_i$ is **strictly dominated in $X$** if some mixture $q$ supported on $X_i$ satisfies $u_i(q, s_{-i}) > u_i(a, s_{-i})$ for every $s_{-i} \in X_{-i}$.

A **strict deletion step** from $X$ removes a family $D = (D_i)$ of sets $D_i \subseteq X_i$, at least one of them nonempty, each $a \in D_i$ strictly dominated in $X$ (each judged in $X$, before any of the batch is removed). A **schedule** is a finite sequence of steps starting at the full game $A$.

- One-at-a-time: every step removes exactly one action.
- Simultaneous: every step removes *all* actions strictly dominated in the current game.
- Arbitrary batches: any nonempty set of currently dominated actions.

A schedule is **terminal** if its last restricted game has no strictly dominated action. Weak deletion steps are defined the same way with weak dominance; weak dominance must be judged with "strictly better somewhere" among the *surviving* opponent profiles.

### Nonemptiness and the round bound

**Theorem 1.** Every strict deletion step from a restricted game leaves every $X_i$ nonempty. Consequently every schedule has at most $\sum_{i \in N} (|A_i| - 1)$ steps, and terminal schedules exist.

*Proof.* Let $X$ be a restricted game and $i$ a player. Since every $X_j$ is nonempty, pick some $s_{-i} \in X_{-i}$ and an action $b \in X_i$ maximizing $u_i(\cdot, s_{-i})$ over the finite set $X_i$. For any mixture $q$ supported on $X_i$, $u_i(q, s_{-i}) = \sum_c q(c)\, u_i(c, s_{-i}) \le u_i(b, s_{-i})$. So no such mixture strictly dominates $b$, and $b$ is not removed. By induction every restricted game in a schedule is nonempty in every coordinate. Each step removes at least one action and each player keeps at least one, so the total number of removed actions, hence of steps, is at most $\sum_i (|A_i| - 1)$. Starting from $A$ and taking steps while some action is dominated therefore ends at a terminal game. ∎

### Schedule independence for strict deletion

**Theorem 2.** All terminal strict deletion schedules from the full game end at the same restricted game: the greatest self-justifying family of week 4. In particular one-at-a-time, simultaneous and arbitrary-batch schedules agree.

The proof needs a lemma relating dominance to beliefs, which in turn needs the minimax theorem. Week 4 states the lemma and gives the proof of Theorem 2; week 9 proves the lemma. (Osborne and Rubinstein, Definition 60.2 and Proposition 61.2.)

### Weak deletion depends on the order

For weak dominance there is no analogue of Theorem 2.

**Example (3 × 2).** Rows T, M, B; columns L, R; both players maximize.

| | L | R |
| --- | --- | --- |
| **T** | (1, 1) | (0, 0) |
| **M** | (1, 1) | (2, 1) |
| **B** | (0, 0) | (2, 1) |

M weakly dominates T (tie at L, better at R) and weakly dominates B (better at L, tie at R).

- Delete T. Remaining rows M, B. The column player: L gives (1, 0), R gives (1, 1), so R weakly dominates L; delete L. Left: $\{M, B\} \times \{R\}$, where every cell is (2, 1).
- Delete B instead. Remaining rows T, M. The column player: L gives (1, 1), R gives (0, 1), so L weakly dominates R; delete R. Left: $\{T, M\} \times \{L\}$, where every cell is (1, 1).

In both end games all payoff pairs are equal, so no player is strictly better anywhere and no further weak deletion is possible: both are terminal. The surviving profiles differ and so do the payoff images, $\{(2, 1)\}$ against $\{(1, 1)\}$ (Osborne and Rubinstein, §4.3).

## Exercises

**A1.** In the 3 × 2 example, check that after deleting T, the column action L is weakly but not strictly dominated.

**A2.** Common payoffs: both players get the entry of $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ (rows T, B; columns L, R). Run weak deletion starting by removing B, and separately starting by removing R. Are both end games terminal? Do the payoffs differ?

**B1.** Row utilities against (L, R): $r_1 = (4, 0)$, $r_2 = (0, 4)$, $r_3 = (1, 1)$. Column utilities in rows $r_1, r_2, r_3$: L gives (1, 1, 3) and R gives (2, 2, 0). Show that deletion by *pure* dominators removes nothing.

**B2.** In B1 allow mixed dominators. Carry out strict deletion to the end and give every dominating mixture.

**B3.** In B1, run the simultaneous schedule and count its rounds. Compare with the bound of Theorem 1.

**C1.** Prove that the simultaneous schedule is terminal once it stops, and that its number of rounds is at most the number of rounds of any terminal one-at-a-time schedule. (Hint: by Theorem 2 both end at the same game; show that each simultaneous round removes everything a one-at-a-time schedule could remove by that point.)

**C2.** Give a game and two terminal weak deletion schedules whose end games have the same payoff images but different surviving profiles.

## Solutions

**A1.** With rows M, B left, the column player's utilities are L: (1, 0) and R: (1, 1). R ties L at M and beats it at B, so R weakly dominates L. Strict dominance fails at M (1 is not greater than 1), and no mixture helps since every mixture of L and R gives exactly 1 at M.

**A2.** T weakly dominates B (tie at L, 1 > 0 at R); L weakly dominates R (tie at T, 1 > 0 at B).
Removing B leaves $\{T\} \times \{L, R\}$ with payoffs 1 and 1; the column player has a tie everywhere, so nothing more is removed.
Removing R leaves $\{T, B\} \times \{L\}$ with payoffs 1 and 1; nothing more is removed.
Both are terminal; the surviving profiles differ, the payoff is 1 in both. (This also answers C2.)

**B1.** For row 3 to be dominated by row 1 we need $4 > 1$ at L and $0 > 1$ at R; the second fails. By row 2: $0 > 1$ at L fails. Rows 1 and 2 are each 0 somewhere where another row is positive, so neither is dominated by a pure row. For the column player, L gives (1, 1, 3) and R gives (2, 2, 0): R is better in rows 1 and 2, L in row 3, so neither dominates. Pure deletion stalls at the start.

**B2.** Round 1: $(\tfrac12, \tfrac12, 0)$ gives $2$ against L and $2$ against R, and $2 > 1$ both times, so row 3 is removed.
Round 2 (rows 1, 2 left): the column player gets 1 from L and 2 from R in both rows, so R strictly dominates L; remove L.
Round 3 (column R only): row 1 gives 0, row 2 gives 4, so row 2 strictly dominates row 1; remove row 1.
End game $\{r_2\} \times \{R\}$, with payoffs (4, 2). It is terminal because each player has one action.

**B3.** Round 1 removes exactly row 3. Row 1 is not dominated: a row mixture $(x, y, z)$ earns $4x + z$ against L, and $4x + z \le 4(x + z) \le 4$, so it never beats row 1's 4 there. Symmetrically row 2 is never beaten against R. A column mixture putting weight $\lambda$ on L earns $2 - \lambda$ in row 1 and $3\lambda$ in row 3; beating R in row 1 needs $2 - \lambda > 2$ and beating L in row 3 needs $3\lambda > 3$, both impossible. Round 2 removes L, round 3 removes row 1: three rounds. The bound of Theorem 1 is $(3 - 1) + (2 - 1) = 3$, attained here.

**C1.** When the simultaneous schedule stops, no action is dominated in its current game, which is the definition of terminal. For the comparison let $Y^k$ be the game after $k$ simultaneous rounds and $Z^k$ the game after the first $k$ steps of another schedule, which removes the batch $D^{k+1}$ at step $k + 1$. If the simultaneous schedule stops after $M \le K$ rounds, where $K$ is the length of the other terminal schedule, there is nothing more to prove; so assume $Y^0, \dots, Y^K$ are all defined. We show $Y^k \subseteq Z^k$ by induction. Let $a \in D^{k+1}_i \cap Y^k_i$. It is strictly dominated in $Z^k$ by a mixture supported on $Z^k_i$; since $Y^k_{-i} \subseteq Z^k_{-i}$, the same mixture beats $a$ on $Y^k_{-i}$ (week 2, C1). That mixture may use actions outside $Y^k_i$, but by the corollary in week 4 some mixture supported on $Y^k_i$ also beats $a$ on $Y^k_{-i}$. So $a$ is dominated in $Y^k$ and the simultaneous round $k + 1$ removes it. Hence $Y^{k+1} \subseteq Z^k \setminus D^{k+1} = Z^{k+1}$. If the other schedule is terminal after $K$ steps with end game $E$, then $Y^K \subseteq E$. The simultaneous schedule's end game $F$ satisfies $F \subseteq Y^K$, and $F = E$ by Theorem 2, so $Y^K = E$ is already terminal: the simultaneous schedule has stopped within $K$ rounds.

**C2.** The game of A2: both end games have payoff image $\{(1, 1)\}$, with surviving profiles $\{(T, L), (T, R)\}$ and $\{(T, L), (B, L)\}$.

## Sources

- Osborne and Rubinstein (1994), §4.2: Definition 60.2 (iterated elimination of strictly dominated actions) and Proposition 61.2; §4.3 (Definition 62.1) for weak domination and order dependence.
- Polak, Yale ECON 159 (2007), for iterated deletion as an early-course topic.

## Library pointers

- [Iterated deletion of strictly dominated strategies](../nash-s-theorem/dominance-and-iterated-deletion/iterated-deletion-of-strictly-dominated-strategies.md) and [iterated strict deletion preserves every mixed Nash equilibrium](../nash-s-theorem/dominance-and-iterated-deletion/iterated-strict-deletion-preserves-every-mixed-nash-equilibrium.md).
- [One weak-dominance deletion step](../nash-s-theorem/weak-dominance-step.md), [a constant rectangle is terminal](../nash-s-theorem/not-weak-dominance-step-of-constant.md), and [iterated weak dominance depends on the order](../nash-s-theorem/iterated-weak-dominance-depends-on-order.md), which is the 3 × 2 example above.
- Lean names: `MathlibExt.GameTheory.WeakDominanceStep`, `MathlibExt.GameTheory.iteratedWeakDominance_depends_on_order`.

- [`elim_pure_stall`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/IteratedDeletion.lean#L91), [`elim_step_three_support`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/IteratedDeletion.lean#L215), [`survivorsTwo_not_mem_B`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/IteratedDeletion.lean#L225), [`orderDependence_payoff_images_ne`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/IteratedDeletion.lean#L233).

- [`nonempty_of_reflTransGen`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/FiniteRationalizability.lean#L580), [`length_le_of_isStrictDeletionStep`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/FiniteRationalizability.lean#L588), [`eq_of_isStrictDeletionTerminal`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/FiniteRationalizability.lean#L709).

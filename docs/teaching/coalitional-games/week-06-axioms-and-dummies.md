# Week 6. Axioms, dummies and null players

Which properties of the Shapley value can you read off its definition, and which ones would you be wrong to expect? This week proves the four standard axioms, fixes the vocabulary (the two textbooks use "dummy" for different things), and shows that efficiency does not buy individual rationality or core membership.

**Objectives.** After this week you can tell null players, OR's dummies and interchangeable players apart, prove that the Shapley value satisfies SYM, DUM, ADD and EFF, and give games in which it is not individually rational or not in a nonempty core.

**Uses.** Prefix telescoping (4.3) and the subset formula (5.3).

**Sources.** OR §14.4.2, pp. 292–293 (dummy, interchangeable players, axioms SYM, DUM, ADD, and the proof that the Shapley value satisfies them); OR Exercise 294.2, p. 294; AGT Definition 15.25 and Theorem 15.26, p. 404.

## Lesson

**6.1 Definitions.** Fix a game $v$ on $N$.

- Player $i$ is a **null player** if $\Delta_i(S) = 0$ for every $S \not\ni i$. This is AGT's "dummy" (Definition 15.25) and ATLAS's `MathlibExt.GameTheory.ShapleyValue.IsNullPlayer` (**ATLAS**).
- Player $i$ is a **dummy** in OR's sense (p. 292) if $\Delta_i(S) = v(\{i\})$ for every $S \not\ni i$: `MathlibExt.GameTheory.ShapleyValue.IsDummy` (**ATLAS**).
- Players $i \ne j$ are **interchangeable** (OR p. 292) if $\Delta_i(S) = \Delta_j(S)$ for every $S$ containing neither, equivalently $v((S \setminus \{i\}) \cup \{j\}) = v(S)$ for every $S$ with $i \in S$, $j \notin S$. ATLAS's `MathlibExt.GameTheory.ShapleyValue.AreInterchangeable` uses the first form (**ATLAS**).

> **Proposition 6.2 (ATLAS; course proof).** A null player is a dummy with $v(\{i\}) = 0$, and a dummy with $v(\{i\}) = 0$ is null. A dummy with $v(\{i\}) \ne 0$ is not null.

> **Proposition 6.3 (ATLAS; course proof).** Let $\tau$ be the transposition of $i$ and $j$. Players $i$ and $j$ are interchangeable if and only if $v(\tau(S)) = v(S)$ for every $S$.

ATLAS's `MathlibExt.GameTheory.ShapleyValue.IsSymmetric φ` asks that $\varphi(v)_{\sigma(i)} = \varphi(v)_i$ for every permutation $\sigma$ with $v(\sigma(S)) = v(S)$ for all $S$ (**ATLAS**). Proposition 6.3 is the bridge from OR's pairwise condition to that permutation form: apply it with $\sigma = \tau$. Proposition 6.2 is `MathlibExt.GameTheory.ShapleyValue.isNullPlayer_iff_isDummy_and`; Proposition 6.3 is `MathlibExt.GameTheory.ShapleyValue.areInterchangeable_iff_charFun_swap_image`, with the forward direction `MathlibExt.GameTheory.ShapleyValue.AreInterchangeable.charFun_swap_image` and the converse `MathlibExt.GameTheory.ShapleyValue.areInterchangeable_of_charFun_swap_image` (**ATLAS**; [ShapleyValueAxiomBridges.lean](../../../MathlibExt/GameTheory/ShapleyValueAxiomBridges.lean)).

> **Theorem 6.4 (ATLAS; course proof).** The Shapley value satisfies
> 1. **SYM**: interchangeable players receive equal payoffs;
> 2. **DUM**: a dummy receives $v(\{i\})$; in particular a null player receives $0$;
> 3. **ADD**: $\varphi(v + w) = \varphi(v) + \varphi(w)$;
> 4. **EFF**: $\sum_i \varphi_i(v) = v(N)$.

In ATLAS: SYM is `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_eq_of_areInterchangeable` (and `shapleyFormula_isSymmetric` in permutation form); DUM is `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_of_isDummy`, with `shapleyFormula_satisfiesNullPlayerAxiom` for null players; additivity is `map_add` for the linear map `shapleyFormula`; EFF is `shapleyFormula_isEfficient` (**ATLAS**; [ShapleyValueAxioms.lean](../../../MathlibExt/GameTheory/ShapleyValueAxioms.lean)).

> **Proposition 6.5 (ATLAS; course proof).** The Shapley value need not be individually rational, and need not lie in the core even when the core is nonempty.

**AGT's version of the axioms.** AGT Definition 15.25 calls a value "a function that assigns to each cost function $c$ a vector $\varphi(c) \in \mathbb{R}^n$ of nonnegative numbers", and Theorem 15.26 states that the Shapley value is the unique value satisfying anonymity, dummy and additivity. Two cautions. Shapley cost shares can be negative (Exercise 1 with a negative standalone worth), so the nonnegativity clause excludes games the formula handles. And without efficiency the uniqueness claim fails: the zero map satisfies anonymity, AGT's dummy axiom (null players get $0$) and additivity, and on any nonempty set of agents it is not the Shapley value (it pays $0$ in $u_N$). OR avoids this by building efficiency into the word "value" (p. 290). Week 7 states and proves the uniqueness theorem with efficiency included.

## Exercises

1. **(a)** On $N = \{1, 2, 3\}$ let $v(S) = 2\cdot[3 \in S] + [\{1, 2\} \subseteq S]$, where $[\cdot]$ is $1$ or $0$. Show that player 3 is a dummy but not null, that 1 and 2 are interchangeable, and compute $\varphi(v)$. Repeat with $2$ replaced by $-3$.
2. **(a)** In OR Example 294.1, $[3; 1, 1, 1, 2]$, show that players 1 and 2 are interchangeable.
3. **(b)** Give a game on two players with a null player, and one with a dummy that is not null.
4. **(b)** Show that the rule $\psi_i(v) = v(N)/n$ satisfies SYM, ADD and EFF but not DUM (OR Exercise 294.2(b)).
5. **(b)** On $N = \{1, 2\}$ let $v(\{1\}) = v(\{2\}) = 1$, $v(N) = 0$. Compute $\varphi(v)$, decide whether it is individually rational, and find the core.
6. **(c)** Prove Propositions 6.2 and 6.3.
7. **(c)** Prove Theorem 6.4, parts 1 and 2, from the definitions (OR's swap argument for SYM, Corollary 5.4 for DUM).

## Solutions

1. For $S \not\ni 3$, $\Delta_3(S) = 2$, so 3 is a dummy with $v(\{3\}) = 2 \ne 0$, not null. For $S$ containing neither 1 nor 2 ($S = \varnothing$ or $\{3\}$), $\Delta_1(S) = \Delta_2(S) = 0$. By Theorem 6.4, $\varphi_3 = 2$, $\varphi_1 = \varphi_2$, and efficiency gives $\varphi_1 + \varphi_2 = v(N) - 2 = 1$: $\varphi = (1/2, 1/2, 2)$. With $-3$: $\varphi = (1/2, 1/2, -3)$, a negative payoff.
2. The weights of 1 and 2 are equal, so for $S$ containing 1 but not 2, $(S \setminus \{1\}) \cup \{2\}$ has the same total weight as $S$ and the same worth.
3. Null: $v(\{1\}) = 0$, $v(\{2\}) = 5$, $v(N) = 5$; player 1 adds nothing anywhere. Dummy, not null: $v(\{1\}) = 4$, $v(\{2\}) = 5$, $v(N) = 9$; player 1 adds $4$ everywhere.
4. Interchangeable players get the same $v(N)/n$; $(v + w)(N)/n = v(N)/n + w(N)/n$; $\sum_i v(N)/n = v(N)$. In Exercise 3's second game, the dummy 1 gets $9/2 \ne 4$.
5. $\varphi_1 = \tfrac12 (v(\{1\}) - 0) + \tfrac12 (v(N) - v(\{2\})) = \tfrac12 - \tfrac12 = 0$, and $\varphi_2 = 0$. Since $0 < 1 = v(\{i\})$, $\varphi$ is not individually rational. The core is empty: $x_1 \ge 1$, $x_2 \ge 1$ and $x_1 + x_2 = 0$ are inconsistent. Efficiency gives a feasible profile, not a stable one.
6. Proposition 6.2: $\Delta_i(\varnothing) = v(\{i\})$, so a null player has $v(\{i\}) = 0$ and then every $\Delta_i(S) = 0 = v(\{i\})$; the converse is the same equation read backwards; if $v(\{i\}) \ne 0$ then $\Delta_i(\varnothing) \ne 0$. Proposition 6.3: if $S$ contains both or neither of $i, j$ then $\tau(S) = S$. If $i \in S$, $j \notin S$, then $\tau(S) = (S \setminus \{i\}) \cup \{j\}$ and interchangeability gives $v(\tau(S)) = v(S)$; the case $j \in S$, $i \notin S$ is symmetric. Conversely, invariance under $\tau$ for $S$ with $i \in S$, $j \notin S$ is the second form of interchangeability.
7. SYM (OR p. 293): pair each order $\pi$ with the order $\pi'$ obtained by swapping the positions of $i$ and $j$. If $i$ precedes $j$ in $\pi$, $P_i(\pi) = P_j(\pi')$ does not contain $j$ or $i$, and $\Delta_i(P) = \Delta_j(P)$ by interchangeability. If $j$ precedes $i$, write $P_i(\pi) = R \cup \{j\}$ and $P_j(\pi') = R \cup \{i\}$; then $m^\pi_i - m^{\pi'}_j = v(R \cup \{i, j\}) - v(R \cup \{j\}) - v(R \cup \{i, j\}) + v(R \cup \{i\}) = v(R \cup \{i\}) - v(R \cup \{j\}) = 0$. Summing over the bijection $\pi \mapsto \pi'$ gives $\varphi_i = \varphi_j$. DUM: every marginal of a dummy is $v(\{i\})$, so by Theorem 5.3 and Corollary 5.4, $\varphi_i = v(\{i\}) \sum_S s!(n-1-s)!/n! = v(\{i\})$.

## Checked in Lean

[ShapleyValueAxioms.lean](../../../MathlibExtTest/GameTheory/ShapleyValueAxioms.lean) checks:

- Exercise 1's distinction on the signed additive game of Week 1: both players are dummies, player $2$ (written `1`) is a dummy of worth $-1$ and not null, and the Shapley value pays $(3, -1)$, a negative payoff.
- A truly null player: in $3\,u_{\{1\}}$ on two players, player $2$ is null, hence a dummy of standalone worth $0$ (Exercise 3, first game).
- The zero rule fails OR's DUM for a dummy of nonzero worth (the caution about AGT's axioms).
- Proposition 6.3: [ShapleyValueAxiomBridges.lean](../../../MathlibExtTest/GameTheory/ShapleyValueAxiomBridges.lean) checks a three-player game in which swapping players $1$ and $2$ fixes every worth, so they are interchangeable and get equal Shapley payoffs, and in which players $1$ and $3$ are not interchangeable, both directly and through the swap.
- Proposition 6.5 and Exercise 5: [ShapleyTwoPlayer.lean](../../../MathlibExt/GameTheory/ShapleyTwoPlayer.lean) proves the two-player formula $\varphi_i = v(\{i\}) + (v(N) - v(\{1\}) - v(\{2\}))/2$ (`MathlibExt.GameTheory.ShapleyTwoPlayer.shapleyFormula_fin_two`), that it is individually rational exactly when $v(\{1\}) + v(\{2\}) \le v(N)$ (`MathlibExt.GameTheory.ShapleyTwoPlayer.shapleyFormula_individuallyRational_fin_two_iff`), and, for Exercise 5's game, $\varphi = (0, 0)$ (`MathlibExt.GameTheory.ShapleyTwoPlayer.shapleyFormula_subadditivePair`), below a standalone worth (`MathlibExt.GameTheory.ShapleyTwoPlayer.exists_shapleyFormula_lt_charFun_singleton`; [the test file](../../../MathlibExtTest/GameTheory/ShapleyTwoPlayer.lean) checks both players), with an empty core (`MathlibExt.GameTheory.ShapleyTwoPlayer.not_exists_isCoreAllocation_subadditivePair`). The core half of Proposition 6.5 is AGT Example 15.24, `MathlibExt.GameTheory.FacilityCostShapley.exists_isGammaCore_and_not_isGammaCore_shapleyFormula`; in worth form, the capstone game $[3; 2, 1, 1]$ of Week 13 has the nonempty core $\{(1, 0, 0)\}$ (`MathlibExt.GameTheory.WeightedVotingExamples.isCoreAllocation_vetoGame_iff`) and its Shapley allocation is not in it (`MathlibExt.GameTheory.WeightedVotingExamples.not_isCoreAllocation_shapleyFormula_vetoGame`).
- Exercise 5 in the test file [ShapleyTwoPlayer.lean](../../../MathlibExtTest/GameTheory/ShapleyTwoPlayer.lean): the value is efficient and below both standalone worths, and the core is empty directly from $x_1 \ge 1$, $x_2 \ge 1$, $x_1 + x_2 = 0$; two players who earn $1$ only together receive $1/2$ each, an individually rational value.
- Exercises 2 and 4 have written solutions only.

## Boundary mistakes

- **Using "dummy" in AGT's sense with OR's axiom.** AGT's dummy is OR's null player; OR's DUM pays a dummy $v(\{i\})$, which may be nonzero or negative.
- **"A dummy is null."** Only when $v(\{i\}) = 0$ (Proposition 6.2). Every null player is a dummy.
- **Reading efficiency as stability.** Exercise 5 is efficient, not individually rational, and the core is empty.
- **Uniqueness from AGT's three displayed axioms.** The zero map satisfies them and, with at least one agent, is not the Shapley value; efficiency is needed (Week 7).
- **Assuming nonnegative shares.** AGT's Definition 15.25 asks for them; the Shapley formula produces negative ones whenever a dummy has negative worth.

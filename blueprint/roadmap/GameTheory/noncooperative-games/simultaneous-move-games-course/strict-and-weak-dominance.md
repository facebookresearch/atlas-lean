# Week 2: Strict and weak dominance, by pure actions and by mixtures

Some actions are bad no matter what the others do. This unit makes "bad" precise in four ways (strict or weak, beaten by a pure action or by a mixture) and shows which of them rule an action out of equilibrium play.

## Learning objectives

After this unit you can:

1. state strict and weak dominance of an action by a pure action and by a mixed strategy, against all opponent profiles or against a restricted set of them;
2. show that a mixture can strictly dominate an action that no pure action dominates, and find exactly when;
3. prove that a strictly dominated action gets probability zero in every mixed equilibrium, and show by example that a weakly dominated action can get positive probability;
4. explain why, inside a restricted game, a dominating mixture must be supported on the player's own surviving actions.

## Prerequisites

- Week 1: best replies and pure Nash equilibrium.
- Probability vectors on a finite set; expected value of a finite random variable. (Week 5 develops mixed profiles in full; here a mixture is only used by one player, compared against fixed pure opponent profiles.)
- Forward reference: the theorem on mixed equilibria below and exercise B3 use mixed profiles and the support condition of weeks 5 and 6. Read them after week 6, or take the support condition on trust until then; nothing in weeks 5 and 6 depends on this unit.

## Lesson

### Four notions

Fix player $i$, an action $a \in A_i$ and a mixed strategy $q$ of player $i$, a probability vector on $A_i$. Write $u_i(q, s_{-i}) = \sum_{b \in A_i} q(b)\, u_i(b, s_{-i})$. Let $R_{-i}$ be a nonempty set of opponent profiles that we call **admissible**; by default it is all of them.

- $q$ **strictly dominates** $a$ on $R_{-i}$ if $u_i(q, s_{-i}) > u_i(a, s_{-i})$ for every $s_{-i} \in R_{-i}$.
- $q$ **weakly dominates** $a$ on $R_{-i}$ if $u_i(q, s_{-i}) \ge u_i(a, s_{-i})$ for every $s_{-i} \in R_{-i}$, with strict inequality for at least one $s_{-i} \in R_{-i}$.

A **pure dominator** is the special case where $q$ is the point mass at one action $b$. These follow Osborne and Rubinstein, Definitions 59.1 and 59.2 (strict and weak domination) and Definition 62.1 (weak domination used in iterated deletion).

Two points need care.

- "Weakly dominates" requires strict improvement *somewhere*. An action is never weakly dominated by an exact copy of itself.
- In a **restricted game**, where each player $j$ is limited to a nonempty subset $X_j \subseteq A_j$, the admissible opponent profiles are those in $X_{-i} = \prod_{j \ne i} X_j$, *and* the dominating mixture must be supported on $X_i$. Restricting only the opponents is not enough: it would let a player use an action that was already removed to remove another. Exercise C2 shows that for strict dominance, when actions are removed one at a time, this extra freedom removes nothing new (week 4 extends this to removals in batches), but the definition we use, and the one iterated deletion needs in week 3, restricts both.

### Strictly dominated actions are never played

**Theorem.** If $a$ is strictly dominated by a mixture $q$ (on all opponent profiles), then $a$ gets probability zero in every mixed Nash equilibrium, and $a$ is played in no pure Nash equilibrium.

*Proof.* Let $\sigma$ be a mixed equilibrium (week 6 gives the condition we use: every action played with positive probability earns the maximal expected payoff against $\sigma_{-i}$). Averaging the strict inequalities $u_i(q, s_{-i}) > u_i(a, s_{-i})$ over $s_{-i}$ with weights $\prod_{j \ne i} \sigma_j(s_j)$ gives $u_i(q, \sigma_{-i}) > u_i(a, \sigma_{-i})$. Since $u_i(q, \sigma_{-i}) = \sum_b q(b) u_i(b, \sigma_{-i})$, some $b$ with $q(b) > 0$ earns strictly more than $a$. So $a$ is not a best reply to $\sigma_{-i}$ and gets weight zero. A pure equilibrium is the special case where all $\sigma_j$ are point masses. ∎

The weak version is false. Weakly dominated actions can be played in a pure equilibrium, and they can get positive weight in a mixed equilibrium (exercise B3).

## Worked example

Row's utilities, against columns L and R, are T: (3, 0), M: (0, 3), B: (c, c) with $c > 0$; the column player's utilities do not matter here.

- No pure action strictly dominates B: T gives 0 < c against R, and M gives 0 < c against L.
- The mixture $(\tfrac12, \tfrac12, 0)$ gives $\tfrac32$ against both columns, so it strictly dominates B exactly when $c < \tfrac32$.
- More generally $(x, 1 - x, 0)$ gives $3x$ against L and $3(1 - x)$ against R; both exceed $c$ iff $c/3 < x < 1 - c/3$, an interval that is nonempty iff $c < \tfrac32$. A mixture $(x, y, z)$ that also puts weight $z$ on B is B itself if $z = 1$; if $z < 1$ it earns $3x + cz$ against L and $3y + cz$ against R, and $3x + cz > c \iff \frac{3x}{1 - z} > c$ (likewise for $y$), so it strictly dominates B exactly when the renormalized mixture $(\frac{x}{1 - z}, \frac{y}{1 - z}, 0)$ of T and M does. So B is strictly dominated by some mixture iff $c < \tfrac32$.
- At $c = \tfrac32$: against the belief "L with probability $\tfrac12$", T and M give $\tfrac32$ and B gives $\tfrac32$, so B is a best reply and is not strictly dominated.

## Exercises

**A1.** In the worked example with $c = 1$, give two different mixtures that strictly dominate B.

**A2.** Show that if action $b$ is strictly dominant for player $i$ (strictly better than every other action against every opponent profile), then the point mass at $b$ strictly dominates every $a \ne b$.

**B1.** In the worked example with $c = 2$, is B weakly dominated by any mixture of T and M?

**B2.** Two actions T and B of the row player give T: (1, 1) and B: (1, 0) against L and R. Show that T weakly but not strictly dominates B.

**B3.** In B2 let the column player's utility be 0 everywhere. Show that "row plays T and B with probability $\tfrac12$ each, column plays L" is a mixed Nash equilibrium. Conclude that a weakly dominated action can have positive probability in equilibrium.

**C1.** Prove: if $q$ strictly dominates $a$ on $R_{-i}$ and $R'_{-i} \subseteq R_{-i}$ is nonempty, then $q$ strictly dominates $a$ on $R'_{-i}$. Show the analogous statement fails for weak dominance.

**C2.** A restricted game $X$ is obtained from the full game by removing one action at a time, each removed action $b$ being strictly dominated, at its removal, by a mixture supported on the actions surviving just before that removal, against the opponent profiles surviving just before it. Suppose $q$ is supported on $A_i$ (possibly on removed actions) and strictly dominates $a \in X_i$ on $X_{-i}$. Prove that some mixture supported on $X_i$ strictly dominates $a$ on $X_{-i}$. (Week 4 obtains the same conclusion for removals in batches, by a different route.)

## Solutions

**A1.** We need $c/3 < x < 1 - c/3$, i.e. $\tfrac13 < x < \tfrac23$. For $x = \tfrac12$: $\tfrac32 > 1$ against both columns. For $x = \tfrac25$: against L $3 \cdot \tfrac25 = \tfrac65 > 1$, against R $3 \cdot \tfrac35 = \tfrac95 > 1$.

**A2.** The point mass at $b$ gives $u_i(b, s_{-i})$, and strict dominance of $b$ says $u_i(b, s_{-i}) > u_i(a, s_{-i})$ for all $s_{-i}$ and $a \ne b$.

**B1.** No. Weak dominance needs a mixture $(x, y, z)$ earning at least 2 against both columns. If $z < 1$ this means $3x + 2z \ge 2$ and $3y + 2z \ge 2$, i.e. $x \ge \tfrac23(1 - z)$ and $y \ge \tfrac23(1 - z)$, so $x + y \ge \tfrac43(1 - z) > 1 - z = x + y$, a contradiction. If $z = 1$ the mixture is B itself, which ties B everywhere and fails the strict-somewhere clause. So B is not even weakly dominated. (Weight on B does not hurt: $(\tfrac14, \tfrac14, \tfrac12)$ earns $\tfrac74$ against both columns, more than $(\tfrac12, \tfrac12, 0)$, but still less than 2.)

**B2.** Against L: $1 \ge 1$ (tie). Against R: $1 > 0$. So T is no worse everywhere and strictly better against R: weak dominance. It is not strict because of the tie at L.

**B3.** Against L, T and B both give 1, so the row mixture $(\tfrac12, \tfrac12)$ earns 1 and no row action earns more. The column player gets 0 whatever happens, so L is a best reply. Both players best-reply, so this is an equilibrium, and the weakly dominated B has probability $\tfrac12$.

**C1.** The strict inequality holds at every point of $R_{-i}$, hence at every point of the smaller set. For weak dominance take B2 with $R' = \{L\}$: the only comparison left is the tie $1 \ge 1$, so the strict-somewhere clause fails.

**C2.** First, a dominator of $b$ can be taken with no weight on $b$: if $r$ strictly dominates $b$ then $r(b) < 1$ (otherwise $u_i(b, s_{-i}) > u_i(b, s_{-i})$), and $r' = (r - r(b)\,\delta_b)/(1 - r(b))$ satisfies $u_i(r, s_{-i}) = r(b)\,u_i(b, s_{-i}) + (1 - r(b))\,u_i(r', s_{-i})$, so $u_i(r', s_{-i}) > u_i(b, s_{-i})$ wherever $r$ beats $b$. Such an $r'$ is supported on actions that survive $b$'s removal.

Now let $b$ be the action in the support of $q$ that was removed *earliest*, and $r'$ its dominator as above. Opponents' surviving sets only shrink, so $r'$ beats $b$ on $X_{-i}$. Replace the weight $q(b)$ on $b$ by $q(b)\, r'$. Against each $s_{-i} \in X_{-i}$ the new mixture earns $u_i(q, s_{-i}) + q(b)\,[u_i(r', s_{-i}) - u_i(b, s_{-i})] > u_i(q, s_{-i}) > u_i(a, s_{-i})$. Every removed action in the new support was removed strictly later than $b$, so the earliest removal step present in the support strictly increases. After at most as many replacements as there were removals, no removed action is left in the support, and the mixture is supported on $X_i$ and still strictly dominates $a$ on $X_{-i}$.

## Sources

- Osborne and Rubinstein (1994), §§4.2–4.3: Definitions 59.1 and 59.2 and Definition 62.1.
- Savani and von Stengel (2006), §2, Lemma 1, for the support condition quoted in the proof (proved in week 6).

## Library pointers

- [Strict, weak and ε-strict dominance by mixed strategies](../nash-s-theorem/dominance-and-iterated-deletion/strict-weak-and-strict-dominance-by-mixed-strategies.md).
- [A strictly dominant strategy strictly dominates each alternative](../nash-s-theorem/is-strictly-dominated-by-mixed-single.md).
- [Mixed Nash equilibria put zero weight on strictly dominated strategies](../nash-s-theorem/dominance-and-iterated-deletion/mixed-nash-equilibria-put-zero-weight-on-strictly-dominated-strategies.md) and [strictly dominated actions are not played in a pure Nash equilibrium](../nash-s-theorem/strictly-dominated-actions-are-never-played-in-equilibrium.md).
- Lean names: [`MathlibExt.GameTheory.StrategicGame.IsStrictlyDominatedByMixed`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/MixedStrategyDominance.lean#L57) and [`MathlibExt.GameTheory.StrategicGame.IsWeaklyDominatedByMixed`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/MixedStrategyDominance.lean#L68). Both restrict the opponents through an optional family of sets and compare against the restricted opponent profiles; they place no restriction on the support of the dominating mixture, so in a restricted game the support condition above is a separate hypothesis. Also `MathlibExt.GameTheory.DominantStrategy.IsStrictlyDominant.isStrictlyDominatedByMixed_single`.

- [`half_isStrictlyDominatedByMixed_iff`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/MixedDominance.lean#L135), [`not_isStrictlyDominatedByMixed_single`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/MixedDominance.lean#L170), [`weakGame_isMixedNash`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/MixedDominance.lean#L253).

- [`exists_isBestResponseToBelief_iff_not_exists_isStrictlyDominatedByMixed`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/BestReplyAlternative.lean#L295).

- [`isStrictlyDominatedIn_of_isStrictlyDominatedByMixed_of_reflTransGen`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/FiniteRationalizability.lean#L664).

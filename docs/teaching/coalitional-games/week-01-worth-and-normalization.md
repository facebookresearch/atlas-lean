# Week 1. Worth, agreements and normalization

Two partners can earn 3 if the first works alone and lose 1 if the second works alone; together they earn 2. Is the second partner worth anything to the partnership? This week fixes what a coalitional game records, what it deliberately leaves out, and which properties the bare definition does not give you.

**Objectives.** After this week you can write a coalitional game as a worth table with $v(\varnothing) = 0$, recognize additive, cohesive and superadditive games and prove how they relate, and explain what a coalitional game leaves out compared with a strategic game.

**Uses.** Nothing from earlier weeks.

**Sources.** OR §13.1, Definition 257.1 and the discussion on pp. 257–258; Definition 258.1 (cohesive games) and the remark after it. For the contrast with strategic and extensive games: OR Chapter 2 (§2.1 strategic games, p. 11; §2.2 Nash equilibrium, p. 14), §6.1 (extensive games with perfect information, pp. 89–97) and §8.3 (infinitely repeated games, pp. 136–140).

## Lesson

**1.1 Definition (OR 257.1).** A *coalitional game with transferable payoff* is a finite set $N$ and a function $v$ assigning to every nonempty coalition $S \subseteq N$ a real number $v(S)$, its *worth*. The set of joint actions of $S$ is the set of all divisions of $v(S)$ among its members.

**1.2 Normalization.** We extend $v$ by $v(\varnothing) = 0$. Nothing in OR depends on $v(\varnothing)$, but sums over orders (Week 4) telescope to $v(N) - v(\varnothing)$, so the convention matters later. The ATLAS structure `MathlibExt.GameTheory.ShapleyValue.CoopGame` has a field `charFun` on all sets of players and a field `empty : charFun ∅ = 0`; games add and scale pointwise and form a real vector space (**ATLAS**).

What the definition omits is as important as what it records. A game says what each coalition can divide; it says nothing about the strategies by which the coalition earns it, and OR's preferred reading (p. 258) is that the actions of players outside $S$ do not affect $v(S)$. A strategic game (OR Chapter 2) or an extensive game (OR §6.1) records strategies and payoffs to each player, and its solution concepts, such as Nash equilibrium, ask whether a *player* gains by changing a *strategy*. Repeated games (OR §8.3) model cooperation sustained by threats over time. None of that is present here: there is no equilibrium condition in a coalitional game, and a coalition's improvement (Week 3) is a statement about numbers, not about deviations. ATLAS has coalitional deviation notions for strategic games, for example `MathlibExt.GameTheory.IsStrongEquilibrium` in [CoalitionalEquilibrium.lean](../../../MathlibExt/GameTheory/CoalitionalEquilibrium.lean); they are about cost functions on strategy profiles and are a different object from `CoopGame`.

**Transferable payoff.** "Transferable" means the members of $S$ may split $v(S)$ in any way, including giving some member a negative amount. If $N = \{1, 2\}$ and $v(N) = 2$, every point of the line $x_1 + x_2 = 2$ is a division, among them $(3, -1)$, $(1, 1)$ and $(10, -8)$. Without transfers a coalition might be able to reach only finitely many payoff profiles; that is the setting of OR §13.5, which this course does not study.

**1.3 Definition (OR 258.1).** A game is *cohesive* if $v(N) \ge \sum_{k=1}^K v(S_k)$ for every partition $\{S_1, \dots, S_K\}$ of $N$. It is *superadditive* if $v(S \cup T) \ge v(S) + v(T)$ for all disjoint $S, T$. OR assumes cohesiveness throughout Chapters 13 and 14 so that forming the grand coalition is optimal, and notes that "the formal analysis is meaningful without the assumption". Superadditivity implies cohesiveness (apply it $K - 1$ times); the converse fails (Exercise 4). ATLAS states Definition 258.1 as `MathlibExt.GameTheory.ShapleyValue.IsCohesive`: the worths of the blocks of every partition of the player set (a `Finpartition`) sum to at most $v(N)$. Superadditivity on finite coalitions is `MathlibExt.GameTheory.ShapleyValue.IsSuperadditive`, and `MathlibExt.GameTheory.ShapleyValue.IsSuperadditive.isCohesive` proves the implication, through `MathlibExt.GameTheory.ShapleyValue.IsSuperadditive.sum_le_charFun_sup` for any pairwise disjoint family (**ATLAS**; [AdditiveGames.lean](../../../MathlibExt/GameTheory/AdditiveGames.lean)).

**1.4 Additive games.** Given real numbers $a_i$ ($i \in N$), the *additive game* is $v(S) = \sum_{i \in S} a_i$, with $v(\varnothing) = 0$. Then $a_i = v(\{i\})$, so an additive game is determined by its singletons.

> **Proposition 1.4 (ATLAS; course proof).** (i) $v$ is additive if and only if $v(S \cup T) = v(S) + v(T)$ for all disjoint $S, T$. (ii) An additive game is cohesive, with equality for every partition. (iii) An additive game is monotone ($S \subseteq T \Rightarrow v(S) \le v(T)$) if and only if every $a_i \ge 0$.

ATLAS's `MathlibExt.GameTheory.ShapleyValue.IsAdditive v` says that some $a$ has $v(S) = \sum_{i \in S} a_i$ for every finite $S$. `MathlibExt.GameTheory.ShapleyValue.isAdditive_iff_charFun_eq_sum_singleton` identifies $a_i$ with $v(\{i\})$; part (i) is `MathlibExt.GameTheory.ShapleyValue.isAdditive_iff_charFun_union`; part (ii) is `MathlibExt.GameTheory.ShapleyValue.IsAdditive.sum_parts_eq`, for every partition of every finite coalition, with `MathlibExt.GameTheory.ShapleyValue.IsAdditive.isCohesive`; part (iii) is `MathlibExt.GameTheory.ShapleyValue.IsAdditive.monotone_iff` (**ATLAS**; [AdditiveGames.lean](../../../MathlibExt/GameTheory/AdditiveGames.lean)).

**1.5 Normalization does not give monotonicity.** Nothing in Definition 1.1 or in $v(\varnothing) = 0$ forces worths to be nonnegative or to grow with the coalition. The opening example has $v(\{2\}) = -1 < 0 = v(\varnothing)$.

## Exercises

1. **(a)** Let $N = \{1, 2\}$, $v(\{1\}) = 3$, $v(\{2\}) = -1$, $v(N) = 2$. Show that $v$ is additive, compute $\Delta_2(\{1\}) = v(N) - v(\{1\})$, and decide whether $v$ is cohesive and whether it is monotone.
2. **(a)** Write the full worth table, including $\varnothing$, of the additive game on $N = \{1, 2, 3\}$ with $a = (4, -2, 1)$.
3. **(b)** For that game, describe the set of all divisions of $v(N)$ and its dimension. Which division gives every player its own worth?
4. **(b)** On $N = \{1, 2, 3\}$ construct a game that is cohesive but not superadditive.
5. **(c)** Prove Proposition 1.4.
6. **(c)** Prove that every superadditive game is cohesive.

## Solutions

1. $v(N) = 2 = 3 + (-1) = v(\{1\}) + v(\{2\})$, and the only nonempty disjoint pair is $\{1\}, \{2\}$, so $v$ is additive with $a = (3, -1)$. $\Delta_2(\{1\}) = 2 - 3 = -1$: adding player 2 lowers the worth. The partitions of $N$ are $\{N\}$ and $\{\{1\}, \{2\}\}$, with sums $2$ and $2$, so $v$ is cohesive with equality. It is not monotone: $\{1\} \subseteq N$ but $v(\{1\}) = 3 > 2 = v(N)$.
2. $v(\varnothing) = 0$, $v(\{1\}) = 4$, $v(\{2\}) = -2$, $v(\{3\}) = 1$, $v(\{1,2\}) = 2$, $v(\{1,3\}) = 5$, $v(\{2,3\}) = -1$, $v(N) = 3$.
3. The divisions are $\{x \in \mathbb{R}^3 : x_1 + x_2 + x_3 = 3\}$, a plane, of dimension $n - 1 = 2$. The division $x = a = (4, -2, 1)$ gives each player $v(\{i\})$; player 2 pays 2 into the pot.
4. Take $v(\{1\}) = v(\{2\}) = 1$, $v(\{1, 2\}) = 1$, $v(N) = 2$ and worth 0 for the other coalitions. Superadditivity fails since $v(\{1\}) + v(\{2\}) = 2 > 1 = v(\{1,2\})$. The five partitions of $N$ have sums $1+1+0 = 2$, $v(\{1,2\}) + v(\{3\}) = 1$, $v(\{1,3\}) + v(\{2\}) = 1$, $v(\{2,3\}) + v(\{1\}) = 1$ and $v(N) = 2$, all at most 2.
5. (i) If $v$ is additive and $S \cap T = \varnothing$, then $\sum_{S \cup T} a_i = \sum_S a_i + \sum_T a_i$. Conversely, set $a_i = v(\{i\})$ and induct on $|S|$: $v(\varnothing) = 0$, and for $i \in S$, $v(S) = v(S \setminus \{i\}) + v(\{i\})$. (ii) For a partition, $\sum_k v(S_k) = \sum_k \sum_{i \in S_k} a_i = \sum_{i \in N} a_i = v(N)$, because each player lies in exactly one block. (iii) If all $a_i \ge 0$ and $S \subseteq T$, then $v(T) - v(S) = \sum_{T \setminus S} a_i \ge 0$. If some $a_i < 0$, then $\varnothing \subseteq \{i\}$ and $v(\{i\}) = a_i < 0 = v(\varnothing)$.
6. Induct on the number $K$ of blocks. $K = 1$ is $v(N) \ge v(N)$. For $K \ge 2$, superadditivity gives $v(S_1 \cup S_2) \ge v(S_1) + v(S_2)$, and $\{S_1 \cup S_2, S_3, \dots, S_K\}$ is a partition with $K - 1$ blocks, so $v(N) \ge v(S_1 \cup S_2) + \sum_{k \ge 3} v(S_k) \ge \sum_k v(S_k)$.

## Checked in Lean

- Exercise 1: the game `projects` in [ExactCoalitionBlocking.lean](../../../MathlibExtTest/GameTheory/ExactCoalitionBlocking.lean) has worths $3$, $-1$ and $2$, and the same signed game `signedGame` in [ConvexGame.lean](../../../MathlibExtTest/GameTheory/ConvexGame.lean) checks `signedGame.charFun {1} < signedGame.charFun ∅`: normalization does not give monotonicity (1.5).
- Exercise 1, as a game of dummies: `signedGame` in [ShapleyValueAxioms.lean](../../../MathlibExtTest/GameTheory/ShapleyValueAxioms.lean) checks the worths $3$ and $-1$ (Week 6 uses it again).
- Definition 1.3: `IsCohesive` and its closure under sums, `MathlibExt.GameTheory.ShapleyValue.IsCohesive.add`, are in [ShapleyValueAxioms.lean](../../../MathlibExt/GameTheory/ShapleyValueAxioms.lean).
- [AdditiveGames.lean](../../../MathlibExtTest/GameTheory/AdditiveGames.lean) checks Exercise 1 (the partners' game is additive and cohesive, adding player $2$ lowers the worth, and the game is not monotone, as Proposition 1.4(iii) predicts from $v(\{2\}) = -1$), Exercise 4 (the game of Solution 4, written with players `0, 1, 2`, is cohesive and not superadditive), a superadditive two-player game whose standalone worths fit into $v(N)$ (Exercise 6), an additive counting game that is monotone, and the empty player type, where every game is additive and cohesive.
- Exercises 2–3 and the written proofs of Proposition 1.4 and Exercise 6 are course proofs; the Lean statements above prove the same results.

## Boundary mistakes

- **"Cohesive" read as "superadditive".** OR's assumption (258.1) compares only partitions of $N$ with $N$ itself; Exercise 4 is cohesive and not superadditive.
- **Worths assumed nonnegative or monotone.** Exercise 1 has a negative worth and a negative marginal contribution; both are allowed.
- **$v(\varnothing)$ forgotten when copying a table from OR.** OR's tables list nonempty coalitions; every formula in Weeks 4–7 needs the extra entry $v(\varnothing) = 0$.
- **Reading a coalition's worth as an equilibrium payoff.** $v(S)$ is a primitive here; no strategic game, and no Nash condition, stands behind it.

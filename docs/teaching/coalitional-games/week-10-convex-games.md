# Week 10. Convex games

In some games a player is worth more to a larger coalition: the more partners already present, the more each newcomer adds. Osborne and Rubinstein state this as a lattice inequality and ask you to show that it puts every marginal vector in the core. This week proves the equivalence of the lattice form with increasing marginal contributions, then the core result, with no monotonicity assumption anywhere.

**Objectives.** After this week you can test a game for convexity in lattice and in marginal form, prove the two forms equivalent, prove that every marginal vector of a convex game is a core allocation without any monotonicity assumption, and separate convexity from monotonicity and from a nonempty core.

**Uses.** The core as an inequality system (3.3) and prefix telescoping (4.3).

**Sources.** OR Exercise 260.4, pp. 260–261 (convex games and the marginal vector of the order $1, \dots, n$); DP Lemma 4 and Theorem 3, pp. 260–261 (graph games with nonnegative weights, "that is, if the game is convex").

## Lesson

**10.1 Definition (OR Exercise 260.4).** A game is *convex* if
$$v(S) + v(T) \le v(S \cup T) + v(S \cap T) \quad \text{for all coalitions } S, T,$$
with $v(\varnothing) = 0$. This is supermodularity on the lattice of coalitions, written in worth orientation; a cost game with the reverse inequality is submodular. ATLAS states it as `MathlibExt.GameTheory.ShapleyValue.CoopGame.IsConvex`, quantifying over all sets of players (**ATLAS**; [ConvexGame.lean](../../../MathlibExt/GameTheory/ConvexGame.lean)).

> **Theorem 10.2 (ATLAS; course proof).** $v$ is convex if and only if marginal contributions increase: $\Delta_i(S) \le \Delta_i(T)$ whenever $S \subseteq T \subseteq N \setminus \{i\}$.

ATLAS's `MetaMathlibExt.SetFunction.IsSupermodularOn f Q` is the increasing-marginal form on the subsets of a set $Q$: $f(P_2) - f(P_2 \cup \{e\}) \le f(P_1) - f(P_1 \cup \{e\})$ for $P_1 \subseteq P_2 \subseteq Q$ and $e \in Q \setminus P_2$, which rearranges to $\Delta_e(P_1) \le \Delta_e(P_2)$ (**ATLAS**; [Supermodular.lean](../../../MathlibExt/Combinatorics/SetFunction/Supermodular.lean)). Theorem 10.2 is what connects it to OR's lattice inequality: `MathlibExt.GameTheory.ShapleyValue.CoopGame.isConvex_iff_isSupermodularOn` states `v.IsConvex ↔ IsSupermodularOn v.charFun Set.univ` for a finite player type (**ATLAS**).

> **Theorem 10.3 (OR Exercise 260.4; ATLAS; course proof).** If $v$ is convex, every marginal vector $m^\pi$ is in the core.

The proof compares, for a coalition $S$, each member's payment in $\pi$ with what the same member adds to the members of $S$ that precede it. Telescoping inside $S$ gives $v(S)$. In ATLAS the comparison is `MathlibExt.GameTheory.ShapleyValue.CoopGame.worth_le_sum_marginalVector` and the theorem is `MathlibExt.GameTheory.ShapleyValue.CoopGame.IsConvex.isCoreAllocation_marginalVector`, with the marginal-form version `isCoreAllocation_marginalVector_of_isSupermodularOn`; no monotonicity hypothesis appears (**ATLAS**).

**What convexity is not.** Convexity does not imply monotonicity (Exercise 3), and a nonempty core does not imply convexity (Exercise 4). Do not replace the hypothesis of Theorem 10.3 by its conclusion.

## Exercises

1. **(a)** The complementarity game $u_N$ on $n \ge 1$ players is worth $1$ on $N$ and $0$ elsewhere. Show it is convex, compute the marginal vector of an order, and describe the core.
2. **(a)** Show that the squared game $v(S) = |S|^2$ on three players is convex, and check that the marginal vector $(1, 3, 5)$ of Week 4, Exercise 4 is in its core.
3. **(b)** Show that every additive game is convex (with equality), including $v(S) = -|S|$, which is strictly decreasing. What are its marginal vectors?
4. **(b)** Show that the majority game $[2; 1, 1, 1]$ violates the lattice inequality, and that $[3; 2, 1, 1]$ violates it although its core is nonempty.
5. **(b)** Show that a nonnegative combination of unanimity games is convex. Is $u_{\{1,2\}} + 2u_N - u_{\{3\}}$ convex?
6. **(c)** Prove Theorem 10.2.
7. **(c)** Prove Theorem 10.3.

## Solutions

1. $u_N$ is a unanimity game, so it is convex by Exercise 5. In any order only the last player completes $N$, so the marginal vector gives $1$ to the last player and $0$ to the others. The core is $\{x \ge 0 : x(N) = 1\}$: singletons give $x_i \ge 0$, and every constraint other than $S = N$ has worth $0$ and follows from $x \ge 0$.
2. $\Delta_i(S) = (|S| + 1)^2 - |S|^2 = 2|S| + 1$ increases with $S$, so Theorem 10.2 applies. For $(1, 3, 5)$: singletons $1, 3, 5 \ge 1$; pairs $4, 6, 8 \ge 4$; total $9$.
3. For additive $v$ both sides of the lattice inequality equal $\sum_{S} a_i + \sum_T a_i$. Every marginal vector of an additive game is $a$, since $\Delta_i(P) = a_i$ for every $P$; for $v(S) = -|S|$ it is $(-1, \dots, -1)$.
4. $[2; 1, 1, 1]$: $S = \{1, 2\}$, $T = \{2, 3\}$ give $1 + 1 > v(N) + v(\{2\}) = 1$. $[3; 2, 1, 1]$ with players $A, B, C$: $S = \{A, B\}$, $T = \{A, C\}$ give $1 + 1 > v(N) + v(\{A\}) = 1 + 0$, yet $(1, 0, 0)$ is in the core (Week 13).
5. Fix nonempty $T$ and coalitions $S, R$. If both contain $T$, both sides of $u_T(S) + u_T(R) \le u_T(S \cup R) + u_T(S \cap R)$ equal $2$; if exactly one does, the left side is $1$ and $S \cup R \supseteq T$; if neither does, the left side is $0$. So each $u_T$ is convex, and nonnegative combinations of convex games, and sums with additive games, are convex. $u_{\{1,2\}} + 2u_N - u_{\{3\}}$ is the nonnegative combination $u_{\{1,2\}} + 2u_N$ plus the additive game $S \mapsto -[3 \in S]$, so it is convex.
6. ($\Rightarrow$) Let $S \subseteq T \subseteq N \setminus \{i\}$ and apply convexity to $S \cup \{i\}$ and $T$: their union is $T \cup \{i\}$ and their intersection is $S$, so $v(S \cup \{i\}) + v(T) \le v(T \cup \{i\}) + v(S)$, i.e. $\Delta_i(S) \le \Delta_i(T)$. ($\Leftarrow$) Let $S \setminus T = \{i_1, \dots, i_k\}$ and $S_r = (S \cap T) \cup \{i_1, \dots, i_r\}$, $T_r = T \cup \{i_1, \dots, i_r\}$. Then $S_{r-1} \subseteq T_{r-1}$ and $i_r \notin T_{r-1}$, so $v(S \cup T) - v(T) = \sum_r \Delta_{i_r}(T_{r-1}) \ge \sum_r \Delta_{i_r}(S_{r-1}) = v(S) - v(S \cap T)$.
7. By Corollary 4.4, $m^\pi(N) = v(N)$. Let $S$ be nonempty and list its members in the order they appear in $\pi$: $s_1, \dots, s_m$. Put $Q_r = \{s_1, \dots, s_{r-1}\}$. Then $Q_r \subseteq P_{s_r}(\pi)$, so by Theorem 10.2, $m^\pi_{s_r} = \Delta_{s_r}(P_{s_r}(\pi)) \ge \Delta_{s_r}(Q_r)$. Summing, $m^\pi(S) \ge \sum_r \bigl(v(Q_{r+1}) - v(Q_r)\bigr) = v(S) - v(\varnothing) = v(S)$. By Corollary 3.3, $m^\pi$ is in the core.

## Checked in Lean

[ConvexGame.lean](../../../MathlibExtTest/GameTheory/ConvexGame.lean) checks:

- Exercise 1 for $n = 2$: the complementarity game is convex in both forms, and both of its marginal vectors are core allocations.
- Exercise 3: the signed additive game $(3, -1)$ is convex although player $2$ alone is worth less than nobody, and its marginal vector $(3, -1)$ is a core allocation.
- Exercise 4, first part: the three-player majority game violates the lattice inequality at $\{1, 2\}$ and $\{2, 3\}$ and the marginal form, and the marginal vector of the order $1, 2, 3$ is blocked by $\{1, 3\}$.
- Exercises 2, 5 and the second part of 4 have written solutions only.

## Boundary mistakes

- **Adding monotonicity.** Theorem 10.3 needs none; $v(S) = -|S|$ is convex and decreasing.
- **"Nonempty core, so convex."** $[3; 2, 1, 1]$ is a counterexample.
- **Checking the lattice inequality only for disjoint $S, T$.** That is superadditivity, which is weaker: $[2; 1, 1, 1]$ is superadditive and not convex.
- **Reversing the inequality in cost orientation.** A cost game shares well when it is submodular, $c(S) + c(T) \ge c(S \cup T) + c(S \cap T)$ (AGT p. 403).

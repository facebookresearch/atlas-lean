# Week 4. One order of arrival

Let the players walk in one at a time and pay each what she adds to the room. The payments always add up to the worth of the grand coalition, whatever the order and whatever the game. That one telescoping sum is the engine of the next three weeks; this week proves it and shows what one order cannot do.

**Objectives.** After this week you can compute the marginal vector of any order, prove that its prefixes telescope to their own worths and its total to $v(N)$, and show by example that one order need not treat indistinguishable players alike.

**Uses.** Normalization $v(\varnothing) = 0$ (1.2).

**Sources.** OR p. 291, Definition 291.2 and the remark after it that the marginal contributions in any ordering sum to $v(N)$; AGT §15.6.1, p. 403 ("incremental cost sharing").

## Lesson

**4.1 Orders and predecessors.** An *order* of $N$ is a bijection $\pi : \{1, \dots, n\} \to N$; $\pi(k)$ is the player in position $k$. There are $n!$ orders. The *predecessors* of $i$ in $\pi$ are $P_i(\pi) = \{j : \pi^{-1}(j) < \pi^{-1}(i)\}$, and the *prefixes* are $A_k(\pi) = \{\pi(1), \dots, \pi(k)\}$, with $A_0 = \varnothing$ and $A_n = N$. Then $P_{\pi(k)}(\pi) = A_{k-1}(\pi)$ and $|P_i(\pi)| = \pi^{-1}(i) - 1$.

**4.2 Marginal vectors.** The *marginal vector* of $\pi$ pays $m^\pi_i = v(P_i(\pi) \cup \{i\}) - v(P_i(\pi)) = \Delta_i(P_i(\pi))$. AGT calls this incremental cost sharing: the first player pays her stand-alone cost, the second the increase, and so on.

> **Theorem 4.3 (prefix telescoping; ATLAS; course proof).** For every game $v$, every order $\pi$ and every $0 \le k \le n$,
> $$\sum_{j=1}^{k} m^\pi_{\pi(j)} = v(A_k(\pi)).$$
> In particular $\sum_{i \in N} m^\pi_i = v(N)$, including when $N = \varnothing$.

> **Corollary 4.4 (ATLAS; course proof).** Every marginal vector is a feasible payoff profile in the sense of OR p. 258.

> **Proposition 4.5 (ATLAS; course proof).** If a table $w$ assigns $w(\varnothing) = c$, possibly nonzero, then the marginal payments of an order sum to $w(N) - c$. Adding the same constant to every entry of a table, $\varnothing$ included, leaves every marginal vector unchanged.

ATLAS's [ShapleyRandomOrder.lean](../../../MathlibExt/GameTheory/ShapleyRandomOrder.lean) represents an order as an equivalence `e : Fin (Fintype.card Player) ≃ Player`. `MathlibExt.GameTheory.ShapleyValue.predecessors e i` is $P_i$, `MathlibExt.GameTheory.ShapleyValue.orderPrefix e k` is $A_k$, and `MathlibExt.GameTheory.ShapleyValue.marginalVector v e` is $m^\pi$. Theorem 4.3 is `MathlibExt.GameTheory.ShapleyValue.sum_marginalVector_orderPrefix` (for $k \le n$) and Corollary 4.4 is `MathlibExt.GameTheory.ShapleyValue.sum_marginalVector` (**ATLAS**). Proposition 4.5 concerns tables with $w(\varnothing) \ne 0$, which `CoopGame` excludes by its `empty` field, so ATLAS states it for an arbitrary function `w : Set Player → ℝ`: `MathlibExt.GameTheory.ShapleyValue.tableMarginalVector w e` is the marginal vector of the table, `MathlibExt.GameTheory.ShapleyValue.sum_tableMarginalVector` gives the total $w(N) - w(\varnothing)$ (and `sum_tableMarginalVector_orderPrefix` the prefix form), `MathlibExt.GameTheory.ShapleyValue.tableMarginalVector_add_const` is the invariance under adding a constant, and `MathlibExt.GameTheory.ShapleyValue.tableMarginalVector_eq_marginalVector_normalizeTable` identifies it with the marginal vector of the normalized game `normalizeTable w`, $S \mapsto w(S) - w(\varnothing)$ (**ATLAS**; [ShapleyOrderTables.lean](../../../MathlibExt/GameTheory/ShapleyOrderTables.lean)).

**What one order cannot do.** One order is efficient but not symmetric: two players who are indistinguishable in the game can receive different payments because they arrived at different times (Exercise 4).

## Exercises

1. **(a)** Let $N = \{1, 2\}$, $v(\{1\}) = v(\{2\}) = 0$, $v(N) = 1$. Compute the marginal vectors of both orders.
2. **(a)** AGT Example 15.2 (p. 387) is the cost game on $\{a, b, c\}$ with $c(\{a\}) = 4$, $c(\{b\}) = 3$, $c(\{c\}) = 3$, $c(\{a, b\}) = 6$, $c(\{b, c\}) = 4$, $c(\{a, c\}) = 7$, $c(\{a, b, c\}) = 8$. Compute the incremental cost shares of the orders $a, b, c$ and $c, b, a$. Compare with the two core allocations AGT lists in Example 15.4 (pp. 387–388).
3. **(a)** For $N = \{1, 2, 3, 4\}$ and $\pi = (3, 1, 4, 2)$, list $P_i(\pi)$ for every $i$ and the prefixes $A_0, \dots, A_4$.
4. **(b)** Let $v(S) = |S|^2$ on $N = \{1, 2, 3\}$. Compute the marginal vector of the order $1, 2, 3$. Are players 1 and 3 indistinguishable in $v$? Do they get the same payment?
5. **(b)** A table has $w(\varnothing) = 5$, $w(\{1\}) = 7$, $w(\{2\}) = 6$, $w(\{1, 2\}) = 10$. Compute both marginal vectors and their sums, and explain the discrepancy with Theorem 4.3.
6. **(c)** Prove Theorem 4.3 and Corollary 4.4.
7. **(c)** Prove Proposition 4.5.

## Solutions

1. Order $1, 2$: $m_1 = v(\{1\}) - v(\varnothing) = 0$, $m_2 = v(N) - v(\{1\}) = 1$. Order $2, 1$: $m_2 = 0$, $m_1 = 1$. The whole surplus goes to whoever arrives second; the two orders reverse who earns it.
2. Order $a, b, c$: $c(\{a\}) = 4$, $c(\{a,b\}) - c(\{a\}) = 2$, $c(\{a,b,c\}) - c(\{a,b\}) = 2$, so shares $(4, 2, 2)$. Order $c, b, a$: $3$ for $c$, $4 - 3 = 1$ for $b$, $8 - 4 = 4$ for $a$, so $(a, b, c) = (4, 1, 3)$. These are exactly the vectors $(4, 2, 2)$ and $(4, 1, 3)$ that Example 15.4 says lie in the core; both sum to $8$, as Theorem 4.3 predicts.
3. Positions: $\pi(1) = 3$, $\pi(2) = 1$, $\pi(3) = 4$, $\pi(4) = 2$. $P_3 = \varnothing$, $P_1 = \{3\}$, $P_4 = \{1, 3\}$, $P_2 = \{1, 3, 4\}$. $A_0 = \varnothing$, $A_1 = \{3\}$, $A_2 = \{1, 3\}$, $A_3 = \{1, 3, 4\}$, $A_4 = N$.
4. $m_1 = 1 - 0 = 1$, $m_2 = 4 - 1 = 3$, $m_3 = 9 - 4 = 5$; the sum is $9 = v(N)$. Players 1 and 3 are indistinguishable (the worth depends only on $|S|$) but receive $1$ and $5$.
5. Order $1, 2$: $m_1 = 7 - 5 = 2$, $m_2 = 10 - 7 = 3$, sum $5$. Order $2, 1$: $m_2 = 1$, $m_1 = 4$, sum $5$. Both sums are $w(N) - w(\varnothing) = 5$, not $w(N) = 10$; Theorem 4.3 assumes $v(\varnothing) = 0$.
6. Induct on $k$. For $k = 0$ the sum is empty and $v(A_0) = v(\varnothing) = 0$. If the identity holds for $k - 1$, then since $P_{\pi(k)} = A_{k-1}$ and $A_{k-1} \cup \{\pi(k)\} = A_k$, adding $m^\pi_{\pi(k)} = v(A_k) - v(A_{k-1})$ gives $v(A_k)$. At $k = n$, $A_n = N$ and, since $\pi$ is a bijection, $\sum_{j=1}^n m^\pi_{\pi(j)} = \sum_{i \in N} m^\pi_i$. When $n = 0$ both sides are $0$. Corollary 4.4 is the case $k = n$.
7. The induction of Solution 6 with $A_0$ worth $c$ gives $\sum_{j \le n} m^\pi_{\pi(j)} = w(N) - c$. Adding a constant $d$ to every entry changes each difference $w(A_k) - w(A_{k-1})$ by $d - d = 0$.

## Checked in Lean

[ShapleyRandomOrder.lean](../../../MathlibExtTest/GameTheory/ShapleyRandomOrder.lean) checks:

- Exercise 1: in the two-player complementarity game `pairGame`, the order $1, 2$ pays $(0, 1)$, the order $2, 1$ pays $(1, 0)$, and one order pays the two interchangeable players differently (Exercise 4's point).
- Theorem 4.3: the total of a marginal vector, both from `sum_marginalVector` and by direct computation; a proper prefix of a three-player order telescoping to its own worth; and the empty player type, where the marginal vector is empty and the grand coalition is worth $0$.
- Exercise 5 and Proposition 4.5: [ShapleyOrderTables.lean](../../../MathlibExtTest/GameTheory/ShapleyOrderTables.lean) checks the table $w(\varnothing) = 5$, $w(\{1\}) = 7$, $w(\{2\}) = 6$, $w(N) = 10$: the two marginal vectors $(2, 3)$ and $(4, 1)$, both totals $5$ rather than $10$, and that shifting the table by $-5$ gives a game with the same marginal vectors. It also checks a three-player prefix and the empty player type.
- Exercise 2: [FacilityCostShapley.lean](../../../MathlibExt/GameTheory/FacilityCostShapley.lean) proves that $(4, 2, 2)$ and $(4, 1, 3)$ are in the cost core of AGT's table (`MathlibExt.GameTheory.FacilityCostShapley.isGammaCore_facilityCost_four_two_two`, `MathlibExt.GameTheory.FacilityCostShapley.isGammaCore_facilityCost_four_one_three`); [the test file](../../../MathlibExtTest/GameTheory/FacilityCostShapley.lean) checks the cost table itself and the six marginal vectors.
- Exercise 3 has a written solution only.

## Boundary mistakes

- **Dropping $v(\varnothing) = 0$.** The order sum is $v(N) - v(\varnothing)$ (Exercise 5).
- **Expecting one order to treat symmetric players alike.** It does not (Exercise 4); averaging over all orders does (Week 6).
- **Confusing "predecessors of $i$" with "the prefix ending at $i$".** $P_i(\pi)$ excludes $i$; $P_i(\pi) \cup \{i\}$ is the prefix ending at $i$.
- **Reading a cost table as a worth table.** In AGT's orientation the first arrival *pays* her stand-alone cost; the arithmetic of Theorem 4.3 is the same, the interpretation is reversed.

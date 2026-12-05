# Week 5. Counting orders and the subset formula

Average the marginal vectors of Week 4 over all $n!$ orders and you get the Shapley value. To compute it without listing $n!$ orders, count how many orders give player $i$ a particular set of predecessors. The count is a product of two factorials, and it turns the average into a sum over coalitions.

**Objectives.** After this week you can count the orders with a given predecessor set, derive Shapley's subset formula from the average over orders, compute the Shapley value of a three- or four-player game by either formula, and prove efficiency.

**Uses.** Prefix telescoping (4.3).

**Sources.** OR Definition 291.2, p. 291; AGT §15.6.1, p. 403 (the probability $s!(n-1-s)!/n!$ and the subset formula); AGT Example 15.24, p. 403; OR Example 294.1, p. 294.

## Lesson

**Definition (OR 291.2).** The *Shapley value* is $\varphi_i(v) = \frac{1}{n!} \sum_{\pi} m^\pi_i$, the average over all orders of $i$'s marginal payment.

> **Lemma 5.1 (ATLAS; course proof).** Let $i \notin S$ with $|S| = s$. The number of orders $\pi$ with $P_i(\pi) = S$ is $s!\,(n - 1 - s)!$.

> **Lemma 5.2 (ATLAS; course proof).** If $i \in S$, no order has $P_i(\pi) = S$.

Lemma 5.2 is not a special case of Lemma 5.1: for $i \in S$ the expression $s!(n-1-s)!$ is positive whenever $s \le n - 1$, but the true count is $0$. The counting formula is stated only for $i \notin S$.

> **Theorem 5.3 (course proof; ATLAS).** For every game $v$ and player $i$,
> $$\varphi_i(v) = \sum_{S \subseteq N \setminus \{i\}} \frac{s!\,(n-1-s)!}{n!}\,\bigl(v(S \cup \{i\}) - v(S)\bigr) = \sum_{T \ni i} \frac{(t-1)!\,(n-t)!}{n!}\,\bigl(v(T) - v(T \setminus \{i\})\bigr),$$
> with $s = |S|$ and $t = |T|$.

The second form substitutes $T = S \cup \{i\}$. ATLAS states it with `MathlibExt.GameTheory.ShapleyValue.shapleyWeight n t` $= (t-1)!\,(n-t)!/n!$, the linear map `MathlibExt.GameTheory.ShapleyValue.shapleyFormula`, and `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_apply` for the sum over $T \ni i$. `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_eq_average_marginal` is the equality of the subset sum with the average over all `Fin (Fintype.card Player) ≃ Player` of $v(P \cup \{i\}) - v(P)$, divided by $n!$; its summand is, by definition, the marginal payment `MathlibExt.GameTheory.ShapleyValue.marginalVector v e i` of Week 4 (**ATLAS**). Lemmas 5.1 and 5.2 are `MathlibExt.GameTheory.ShapleyValue.card_orders_predecessors_eq` and `MathlibExt.GameTheory.ShapleyValue.card_orders_predecessors_eq_of_mem`: the number of orders `e` with `predecessors e i = S` is `S.card.factorial * (Fintype.card Player - 1 - S.card).factorial` when $i \notin S$ and $0$ when $i \in S$ (**ATLAS**). The `shapleyWeight` docstring warns that it uses natural-number subtraction and that values outside $1 \le t \le n$, such as `shapleyWeight n 0 = 1`, are not probabilities.

> **Corollary 5.4 (ATLAS; course proof).** $\sum_{S \subseteq N \setminus \{i\}} s!\,(n-1-s)!/n! = 1$.

In ATLAS: `MathlibExt.GameTheory.ShapleyValue.sum_factorial_mul_factorial` (the counts $s!(n-1-s)!$ over $S \subseteq N \setminus \{i\}$ add up to $n!$) and `MathlibExt.GameTheory.ShapleyValue.sum_factorial_mul_factorial_div` (the weights add up to $1$) (**ATLAS**; [ShapleyOrderTables.lean](../../../MathlibExt/GameTheory/ShapleyOrderTables.lean)).

> **Corollary 5.5 (course proof; ATLAS).** $\sum_{i \in N} \varphi_i(v) = v(N)$.

The course proof of 5.5 averages Corollary 4.4 over orders. ATLAS proves the same statement, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_isEfficient`, from the subset formula with the weight identity `MathlibExt.GameTheory.ShapleyValue.shapleyWeight_telescope`: for $1 \le k \le n$, $k\,w(n, k) - (n - k)\,w(n, k + 1)$ is $1$ if $k = n$ and $0$ otherwise (**ATLAS**).

## Exercises

1. **(a)** For $N = \{1, 2, 3, 4\}$, $i = 1$ and $S = \{2, 3\}$, list the orders with $P_1(\pi) = S$ and compare their number with Lemma 5.1.
2. **(a)** For $n = 3$ compute $(t-1)!(3-t)!/3!$ for $t = 1, 2, 3$, and check Corollary 5.4 for one player.
3. **(a)** Compute the Shapley cost shares of AGT Example 15.2 (Week 4, Exercise 2) with the subset formula. Check your answer against AGT Example 15.24.
4. **(b)** OR Example 294.1 is the weighted majority game $[3; 1, 1, 1, 2]$: a coalition wins (worth 1) when its weights total at least 3. Compute $\varphi_4$ by counting the orders in which player 4's arrival turns a losing coalition into a winning one, then find $\varphi_1, \varphi_2, \varphi_3$ without further counting.
5. **(b)** Let $i \in S$, $|S| = 1$, $n = 3$. Evaluate $s!(n-1-s)!$ and the true number of orders with $P_i(\pi) = S$.
6. **(c)** Prove Lemmas 5.1 and 5.2.
7. **(c)** Prove Theorem 5.3, then Corollaries 5.4 and 5.5.

## Solutions

1. Player 1 must be third, preceded by 2 and 3 in either order and followed by 4: $(2, 3, 1, 4)$ and $(3, 2, 1, 4)$. Lemma 5.1 gives $2!\,1! = 2$.
2. $t = 1$: $0!\,2!/6 = 1/3$; $t = 2$: $1!\,1!/6 = 1/6$; $t = 3$: $2!\,0!/6 = 1/3$. These match the checked example in [ShapleyValueFormula.lean](../../../MathlibExtTest/GameTheory/ShapleyValueFormula.lean). For one player there is one coalition $T \ni i$ of size 1, two of size 2 and one of size 3: $1/3 + 2/6 + 1/3 = 1$.
3. For $a$: $\tfrac13 \cdot 4 + \tfrac16 (6 - 3) + \tfrac16 (7 - 3) + \tfrac13 (8 - 4) = \tfrac{4}{3} + \tfrac12 + \tfrac23 + \tfrac43 = \tfrac{23}{6}$. Likewise $\varphi_b = \tfrac13 \cdot 3 + \tfrac16 (6 - 4) + \tfrac16 (4 - 3) + \tfrac13 (8 - 7) = \tfrac{11}{6}$ and $\varphi_c = \tfrac13 \cdot 3 + \tfrac16 (7 - 4) + \tfrac16 (4 - 3) + \tfrac13 (8 - 6) = \tfrac73$. These are AGT's values; they sum to $48/6 = 8 = c(N)$.
4. Player 4 (weight 2) is decisive exactly when the players before it have total weight 1 or 2, i.e. when it is second or third. That is $2 \cdot 3! = 12$ of the $24$ orders, so $\varphi_4 = 1/2$. Players 1, 2, 3 play identical roles, so they share the remaining $1/2$ equally (Week 6 makes "identical roles" precise), giving OR's $(1/6, 1/6, 1/6, 1/2)$.
5. $s!(n - 1 - s)! = 1!\,1! = 1$, but $i$ is never its own predecessor, so the count is $0$.
6. Lemma 5.1: an order with $P_i(\pi) = S$ puts the players of $S$ in positions $1, \dots, s$, player $i$ in position $s + 1$, and the other $n - 1 - s$ players after it. Conversely each choice of an ordering of $S$ and an ordering of $N \setminus (S \cup \{i\})$ gives one such order. The map is a bijection, so there are $s!\,(n - 1 - s)!$. Lemma 5.2: $i \notin P_i(\pi)$ for every $\pi$.
7. Group the orders by $P_i(\pi)$: $\sum_\pi m^\pi_i = \sum_{S \subseteq N \setminus \{i\}} \#\{\pi : P_i(\pi) = S\}\,\Delta_i(S)$, and Lemma 5.1 gives the count; Lemma 5.2 shows no other $S$ occurs. Divide by $n!$. Corollary 5.4: apply Theorem 5.3 to the game $v(S) = |S|$, for which every marginal is $1$ and so $\varphi_i = 1$; or count directly, $\sum_{s=0}^{n-1} \binom{n-1}{s} s!(n-1-s)!/n! = n \cdot (n-1)!/n! = 1$. Corollary 5.5: by Corollary 4.4 each marginal vector sums to $v(N)$, so their average does.

## Checked in Lean

- Exercises 1 and 5: [ShapleyRandomOrder.lean](../../../MathlibExtTest/GameTheory/ShapleyRandomOrder.lean) checks that two of the $24$ orders of four players give player $1$ (written `0` there) the predecessor set of two other players, both by Lemma 5.1 and by enumerating all $24$ orders, and that a set containing the player is never its predecessor set although $s!(n-1-s)!$ is positive.
- Exercise 2: the weights $1/3, 1/6, 1/3$ are checked in [ShapleyValueFormula.lean](../../../MathlibExtTest/GameTheory/ShapleyValueFormula.lean).
- Theorem 5.3 on a game with only a grand-coalition worth: [ShapleyRandomOrder.lean](../../../MathlibExtTest/GameTheory/ShapleyRandomOrder.lean) computes the three-player value $1/3$ by enumerating orders and, independently, from the subset formula.
- Corollary 5.4 and Exercise 2: [ShapleyOrderTables.lean](../../../MathlibExtTest/GameTheory/ShapleyOrderTables.lean) checks the counts $2, 1, 1, 2$ for the coalitions without one of three players, adding up to $3! = 6$, the frequencies $1/3, 1/6, 1/6, 1/3$ adding up to $1$, the overcount when coalitions containing the player are included (Exercise 5's point), and the one-player case.
- Exercise 3: `MathlibExt.GameTheory.FacilityCostShapley.shapleyFormula_facilityCost` proves AGT's values $(23/6, 11/6, 7/3)$ ([FacilityCostShapley.lean](../../../MathlibExt/GameTheory/FacilityCostShapley.lean)), and [the test file](../../../MathlibExtTest/GameTheory/FacilityCostShapley.lean) checks the incremental costs of each agent summed over all $3! = 6$ orders of arrival, $23, 11, 14$, and the six marginal vectors.
- Exercise 4: OR Example 294.1, $[3; 1, 1, 1, 2]$, is the case $m = 3$ of `MathlibExt.GameTheory.LargePartyVoting.shapleyFormula_largePartyGame_zero` with the large party relabeled (Week 12, Exercise 2).
- Exercise 4's counting argument has a written solution only.

## Boundary mistakes

- **Applying the count to $i \in S$.** The formula is not $0$ there; the count is (Exercise 5).
- **Indexing weights by $|S|$ in one form and $|T|$ in the other.** With $T = S \cup \{i\}$, $t = s + 1$; mixing the two shifts every weight.
- **Reading `shapleyWeight n 0` as a probability.** It equals $1$ and never enters the formula.
- **Assuming the Shapley value is a core allocation.** AGT Example 15.24 shows $\varphi_b + \varphi_c = 25/6 > 4 = c(\{b, c\})$ although the core is nonempty (Week 11).

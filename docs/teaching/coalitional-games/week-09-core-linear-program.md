# Week 9. The core as a linear program and its dual

Asking whether the core is empty is asking whether a system of linear inequalities has a solution, and linear programming duality turns a "no" into a short certificate: a balanced collection of weights whose weighted worth exceeds the grand coalition's. This week states the two programs as Jain and Mahdian write them, in cost orientation, translates them to worths, and proves that a game has a nonempty core exactly when no certificate exists.

**Objectives.** After this week you can write the two linear programs of a cost-sharing game, translate between cost and worth orientation, prove that a game has a nonempty core exactly when no balanced certificate exists, and produce a certificate for an empty core with signed costs.

**Uses.** Weak duality (8.3).

**Sources.** AGT §15.2.1, pp. 387–389: Definition 15.3 (cost core), Example 15.4, Definition 15.5, Theorem 15.6 and its proof with LPs (15.1) and (15.2). OR Proposition 262.1 and its proof, pp. 262–263 (worth orientation, by a separating hyperplane). O. N. Bondareva, *Problemy Kibernetiki* 10 (1963), 119–139, and L. S. Shapley, *Naval Research Logistics Quarterly* 14 (1967), 453–460, as cited in [BondarevaShapley.lean](../../../MathlibExt/GameTheory/BondarevaShapley.lean).

## Lesson

**Cost orientation (AGT Definition 15.3).** For a cost function $c$ on the agent set $A$, a vector $\alpha \in \mathbb{R}^A$ is in the *core* if $\sum_{j \in A} \alpha_j = c(A)$ (budget balance) and $\sum_{j \in S} \alpha_j \le c(S)$ for every $S \subseteq A$ (no coalition is overcharged). The inequalities point **up**: in cost orientation a coalition objects to paying more than its own cost. Nothing requires $\alpha_j \ge 0$.

**The two programs (AGT p. 388).**

$$\text{(15.1)}\quad \max \sum_{j \in A} \alpha_j \quad \text{subject to} \quad \sum_{j \in S} \alpha_j \le c(S) \ \text{for all } S \subseteq A, \quad \alpha \in \mathbb{R}^A \text{ unrestricted};$$

$$\text{(15.2)}\quad \min \sum_{S \subseteq A} \lambda_S\, c(S) \quad \text{subject to} \quad \sum_{S \ni j} \lambda_S = 1 \ \text{for all } j \in A, \quad \lambda_S \ge 0.$$

The constraint for $S = A$ bounds (15.1) by $c(A)$, so the core is nonempty exactly when (15.1) reaches $c(A)$. The feasible points of (15.2) are the balanced collections of Week 8; the variable $\lambda_\varnothing$ multiplies $c(\varnothing) = 0$ and covers nobody, so it can be dropped. AGT then invokes strong LP duality: the two optima are equal. ATLAS proves this for every cost game: `MathlibExt.GameTheory.ApproximateCore.costCoreLP_optimum_attained` gives a real number that is the greatest value of (15.1) and the least value of (15.2), so both optima are attained and equal, and `MathlibExt.GameTheory.ApproximateCore.exists_costShares_balancedWeights_total_eq` gives a primal point and a balanced collection with equal objectives (**ATLAS**; [CoreLPOptimum.lean](../../../MathlibExt/GameTheory/CoreLPOptimum.lean)). The course does not prove LP duality in general.

> **Theorem 9.1 (Bondareva–Shapley, worth orientation; ATLAS).** A game $v$ on a finite player set has a core allocation if and only if it is balanced.

This is `MathlibExt.GameTheory.BondarevaShapleyWanted.bondareva_shapley`: `(∃ x, IsCoreAllocation v x) ↔ IsBalanced v` (**ATLAS**). The forward direction is Theorem 8.3; the converse in ATLAS goes through a separation argument, as in OR's proof.

> **Theorem 9.2 (AGT Theorem 15.6, cost orientation; ATLAS; course proof from 9.1).** A cost game $c$ has a nonempty core if and only if $\sum_S \lambda_S c(S) \ge c(A)$ for every balanced collection $\lambda$.

The translation is negation: $\alpha$ is in the cost core of $c$ if and only if $-\alpha$ is in the worth core of the game $-c$. ATLAS records this as `MathlibExt.GameTheory.ApproximateCore.isGammaCore_one_iff_isCoreAllocation`: $\alpha$ is in the $1$-core of $c$ (`IsGammaCore c 1 α`) exactly when `IsCoreAllocation (-c) (-α)` (**ATLAS**). Theorem 9.2 itself is `MathlibExt.GameTheory.ApproximateCore.exists_costCore_iff` ([CoreDualCertificate.lean](../../../MathlibExt/GameTheory/CoreDualCertificate.lean)) (**ATLAS**).

> **Corollary 9.3 (dual certificate; ATLAS; course proof from 9.1).** Exactly one of the following holds: (i) the core of $v$ is nonempty; (ii) there is a balanced collection $\lambda$ with $\sum_S \lambda_S v(S) > v(N)$. In cost orientation, (ii) reads $\sum_S \lambda_S c(S) < c(A)$.

The cost form of Corollary 9.3 is `MathlibExt.GameTheory.ApproximateCore.no_costCore_iff_exists_certificate`: there is no $\alpha$ in the $1$-core exactly when some `IsBalancedWeights w` has $\sum_S w(S)\, c(S) < c(A)$ (**ATLAS**). The worth form is `MathlibExt.GameTheory.ApproximateCore.not_exists_isCoreAllocation_iff_exists_balancedGap`, with the Bondareva–Shapley theorem `MathlibExt.GameTheory.BondarevaShapleyWanted.bondareva_shapley` and `MathlibExt.GameTheory.ApproximateCore.isBalanced_iff_forall_isBalancedWeights` for balancedness over weights with zero empty weight, and `MathlibExt.GameTheory.ApproximateCore.not_isCoreAllocation_of_balancedGap` to apply one certificate to a given profile (**ATLAS**; [CoreWorthCertificate.lean](../../../MathlibExt/GameTheory/CoreWorthCertificate.lean)). Corollary 9.3 is a threshold statement: it decides whether the optimum of (15.1) reaches $c(A)$. The value of the optimum when it does not is the strong duality of `costCoreLP_optimum_attained`.

## Exercises

1. **(a)** In AGT Example 15.2 (Week 4, Exercise 2), verify all seven coalition constraints and budget balance for $(4, 2, 2)$ and $(4, 1, 3)$.
2. **(a)** Let $c'$ agree with AGT Example 15.2 except $c'(\{a, c\}) = 5$. Show that the half-pair collection certifies an empty core. (AGT Example 15.4 obtains $c(\{a, c\}) = 5$ by adding a facility and makes the same half-pair argument against $c(\{a, b, c\})$; the course stipulates $c'$ to keep every other cost fixed.)
3. **(b)** Signed worths. Let $v(\{i\}) = -1$ for $i = 1, 2, 3$. (i) With pairs worth $1$ and $v(N) = 1$, give a certificate that the core is empty. (ii) With pairs worth $0$ and $v(N) = 0$, find a core allocation and use it to show directly that no certificate exists.
4. **(b)** Solve (15.1) and (15.2) for two agents with costs $c_1, c_2, c_{12}$. When is the core nonempty?
5. **(b)** A single agent has cost $-2$ (a rebate). Find its core share, and say what assuming nonnegative shares would wrongly conclude.
6. **(c)** Prove Theorem 9.2 from Theorem 9.1.
7. **(c)** Prove Corollary 9.3, in both orientations.

## Solutions

1. For $(4, 2, 2)$: singletons $4 \le 4$, $2 \le 3$, $2 \le 3$; pairs $6 \le 6$, $4 \le 4$ ($b, c$), $6 \le 7$ ($a, c$); total $8 = 8$. For $(4, 1, 3)$: $4 \le 4$, $1 \le 3$, $3 \le 3$; $5 \le 6$, $4 \le 4$, $7 \le 7$; total $8$.
2. $\lambda_{ab} = \lambda_{bc} = \lambda_{ac} = 1/2$ is balanced and $\sum \lambda_S c'(S) = (6 + 4 + 5)/2 = 7.5 < 8 = c'(A)$, so by Corollary 9.3 the cost core of $c'$ is empty. Directly: adding the three pair constraints gives $2\alpha(A) \le 15$, which contradicts $\alpha(A) = 8$.
3. (i) Half pairs: $\tfrac12 \cdot 3 = \tfrac32 > 1$. (ii) $x = (0, 0, 0)$: $x(N) = 0$, pairs $0 \ge 0$, singletons $0 \ge -1$. By Theorem 8.3, every balanced $\lambda$ has $\sum \lambda_S v(S) \le x(N) = 0 = v(N)$.
4. (15.1): maximize $\alpha_1 + \alpha_2$ subject to $\alpha_1 \le c_1$, $\alpha_2 \le c_2$, $\alpha_1 + \alpha_2 \le c_{12}$; the optimum is $\min(c_1 + c_2, c_{12})$. (15.2): coverage gives $\lambda_1 = \lambda_2 = 1 - t$, $\lambda_{12} = t$ with $t \in [0, 1]$, objective $(1 - t)(c_1 + c_2) + t\,c_{12}$, minimum $\min(c_1 + c_2, c_{12})$. The optima agree, and the core is nonempty iff the optimum is $c_{12}$, i.e. iff $c_{12} \le c_1 + c_2$.
5. Budget balance forces $\alpha = -2$, and the only nonempty coalition is charged $-2 \le -2$. The share is negative: the agent is paid. Assuming $\alpha \ge 0$ would declare the core empty. The checked example `rebateCosts` in [ApproximateCore.lean](../../../MathlibExtTest/GameTheory/ApproximateCore.lean) uses this game and turns its cost-core share into a worth-core allocation with `isGammaCore_one_iff_isCoreAllocation`.
6. $\alpha$ satisfies $\alpha(A) = c(A)$ and $\alpha(S) \le c(S)$ for all $S$ iff $-\alpha$ satisfies $(-\alpha)(A) = (-c)(A)$ and $(-\alpha)(S) \ge (-c)(S)$, i.e. $-\alpha$ is in the worth core of $-c$. By Theorem 9.1 that core is nonempty iff $\sum \lambda_S (-c)(S) \le (-c)(A)$ for every balanced $\lambda$, i.e. iff $\sum \lambda_S c(S) \ge c(A)$.
7. If (i) holds, Theorem 8.3 rules out (ii). If (i) fails, Theorem 9.1 says $v$ is not balanced, so some $\lambda \ge 0$ with exact coverage has $\sum \lambda_S v(S) > v(N)$; that is (ii). In cost orientation apply this to $-c$ (Solution 6).

## Checked in Lean

- Exercise 4 with $c_1 = c_2 = 2$, $c_{12} = 5$: [CoreDualCertificate.lean](../../../MathlibExtTest/GameTheory/CoreDualCertificate.lean) checks that the singleton cover costs $4 < 5$ and so the cost core is empty, that weak duality bounds a feasible point that does not recover the full cost, and that a negative cost admits a negative charge and no certificate.
- Strong duality on three agents (singletons and pairs cost $1$, all three cost $2$): [CoreLPOptimum.lean](../../../MathlibExtTest/GameTheory/CoreLPOptimum.lean) checks that the common optimum is $3/2$, attained by equal charges $1/2$ and by the half-pair weights, while the full budget $2$ is infeasible. It also checks a game with no nonnegative feasible charges and the empty agent type.
- Exercise 5: `rebateCosts` in [ApproximateCore.lean](../../../MathlibExtTest/GameTheory/ApproximateCore.lean).
- Exercise 1: `MathlibExt.GameTheory.FacilityCostShapley.isGammaCore_facilityCost_four_two_two` and `MathlibExt.GameTheory.FacilityCostShapley.isGammaCore_facilityCost_four_one_three` ([FacilityCostShapley.lean](../../../MathlibExt/GameTheory/FacilityCostShapley.lean)).
- The worth form of Corollary 9.3 on two players: for the game of Week 6, Exercise 5, [the test file](../../../MathlibExtTest/GameTheory/ShapleyTwoPlayer.lean) checks that the singleton weights give the positive gap $1 + 1 > 0$, and `MathlibExt.GameTheory.ShapleyTwoPlayer.not_exists_isCoreAllocation_subadditivePair` proves the empty core ([ShapleyTwoPlayer.lean](../../../MathlibExt/GameTheory/ShapleyTwoPlayer.lean)); [CoreWorthCertificate.lean](../../../MathlibExtTest/GameTheory/CoreWorthCertificate.lean) tests the worth-form certificates: the half-pair gap $3/2 > 1$ empties the core of the three-player majority game and refutes the equal split, the same weights reach only equality on the veto game $[3; 2, 1, 1]$, whose core contains $(1, 0, 0)$, and with no players no balanced family has a positive gap.
- Exercises 2–3 and Theorem 9.2's proof by negation have written proofs only.

## Boundary mistakes

- **Writing the cost core with lower bounds.** In cost orientation coalitions are bounded **above** by their costs; the worth core has lower bounds.
- **Assuming nonnegative shares.** (15.1) leaves $\alpha$ unrestricted; Exercise 5 has a negative core share.
- **Mixing orientations in a certificate.** A worth certificate has $\sum \lambda_S v(S) > v(N)$; a cost certificate has $\sum \lambda_S c(S) < c(A)$.
- **Claiming the optimum of (15.1) from Corollary 9.3.** The corollary decides whether the optimum equals $c(A)$; the value of the optimum when it does not comes from strong duality (`costCoreLP_optimum_attained`), a separate theorem.
- **Testing only the half-pair collection.** It certifies emptiness for three-player majority-type games; Exercise 263.2 of Week 8 needs different weights.

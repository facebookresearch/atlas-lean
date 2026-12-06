# Week 10: Primal and dual certificates for the value

The value of a zero-sum game is the optimum of a linear program, and the column player's program is its dual. This gives the most useful fact about zero-sum games in practice: a pair of feasible strategies and bounds with equal objectives is a *certificate*, checkable by arithmetic alone, that the strategies are optimal and the number is the value.

## Learning objectives

After this unit you can:

1. write the row and column players' linear programs with free (signed) bound variables;
2. prove weak duality $t \le p^{\mathsf T} A q \le w$ for feasible points;
3. prove that equal feasible bounds certify optimality of both strategies and the value, and that by strong duality such certificates always exist;
4. convert the programs to a form with nonnegative variables by splitting a signed number, and explain why this is necessary;
5. recognize that feasible but unequal bounds bracket the value without certifying anything.

## Prerequisites

- Week 9: matrix games, maximin, minimax, value, saddle points.
- Linear programs: feasibility, objective, optimality; the statement of strong duality.

## Lesson

### The two programs

Let $A$ be a real $m \times n$ matrix, $m, n \ge 1$.

**Row's program.** Maximize $t$ over $p \in \Delta_m$ and $t \in \mathbb{R}$ subject to $t \le (p^{\mathsf T} A)_j$ for every column $j$.

**Column's program.** Minimize $w$ over $q \in \Delta_n$ and $w \in \mathbb{R}$ subject to $(A q)_i \le w$ for every row $i$.

The bounds $t$ and $w$ are **free**: they can be negative. A feasible $(p, t)$ says "playing $p$ guarantees at least $t$", a feasible $(q, w)$ says "playing $q$ concedes at most $w$". (von Stengel, §2, Theorem 1 and the programs (4)–(9); Roughgarden, CS261 Lecture 10, §1.4.)

### Weak duality

**Lemma.** If $(p, t)$ and $(q, w)$ are feasible, then $t \le p^{\mathsf T} A q \le w$.

*Proof.* $p^{\mathsf T} A q = \sum_j q_j (p^{\mathsf T} A)_j \ge \sum_j q_j\, t = t$, using $q_j \ge 0$ and $\sum_j q_j = 1$. Similarly $p^{\mathsf T} A q = \sum_i p_i (A q)_i \le w$. ∎

### Certificates

**Theorem.** (i) If $(p, t)$ and $(q, w)$ are feasible and $t = w$, then $(p, t)$ is optimal for row's program, $(q, w)$ is optimal for column's, $t = w = v(A)$, and $(p, q)$ is a saddle point. (ii) Such a pair always exists.

*Proof.* (i) For any feasible $(p', t')$, weak duality with $(q, w)$ gives $t' \le w = t$, so $t$ is optimal; symmetrically $w$ is optimal. Next, $t \le \min_j (p^{\mathsf T} A)_j = \min_{q'} p^{\mathsf T} A q' \le \underline v \le \overline v \le \max_{p'} p'^{\mathsf T} A q = \max_i (A q)_i \le w$, and $t = w$ forces equality throughout, so $p$ attains the maximin, $q$ the minimax, and both equal $v(A)$; week 9 then gives the saddle inequalities.
(ii) Take optimal strategies $p^\ast, q^\ast$ from the minimax theorem and $t = w = v(A)$. Feasibility is the statement that $p^\ast$ guarantees $v$ and $q^\ast$ concedes at most $v$. (Alternatively: row's program is feasible and bounded, so strong duality gives optimal solutions of both with equal objective. This is von Stengel's §2, Theorem 2 route to the minimax theorem.) ∎

### Nonnegative variables and the signed split

Standard-form linear programs, and the strong duality theorem as usually stated, use variables $x \ge 0$. The probabilities are nonnegative, but $t$ and $w$ are not. Write $t = t^+ - t^-$ with $t^+ = \max(t, 0) \ge 0$ and $t^- = \max(-t, 0) \ge 0$, and similarly for $w$. Row's program becomes: maximize $t^+ - t^-$ over $(p, t^+, t^-) \ge 0$ subject to $t^+ - t^- - (p^{\mathsf T} A)_j \le 0$ for all $j$, $\sum_i p_i \le 1$ and $-\sum_i p_i \le -1$. Every feasible $(p,t)$ lifts to $(p,t^+,t^-)$ with the same objective. Conversely, any feasible $(p,a,b)$ projects to $(p,a-b)$ with the same objective; both $a$ and $b$ can be positive, so this need not be the canonical lift. Without the split, a game whose value is negative would have no feasible point with the right objective (exercise B2).

**Why the dual is column's program.** Give the $n$ payoff inequalities multipliers $q_j\ge0$, and the two inequalities for $\sum_i p_i=1$ multipliers $\alpha,\beta\ge0$. The dual minimizes $\alpha-\beta$. Each $p_i$ gives the constraint $-(Aq)_i+\alpha-\beta\ge0$. The variables $t^+$ and $t^-$ give $\sum_j q_j\ge1$ and $-\sum_j q_j\ge-1$, respectively. Thus $q\in\Delta_n$ and $w=\alpha-\beta$ satisfies $Aq\le w$; conversely any such $w$ has a nonnegative split. Row's program is feasible (take any $p$ and $t=\min_{ij} A_{ij}$) and bounded above by $\max_{ij} A_{ij}$ (any $q$ with this $w$ is dual feasible). Strong LP duality therefore supplies equal optimal objectives without assuming minimax.

## Worked example

$A = \begin{pmatrix} 4 & 1 \\ 2 & 3 \end{pmatrix}$ from week 9. Take $p = (\tfrac14, \tfrac34)$, $t = \tfrac52$ and $q = (\tfrac12, \tfrac12)$, $w = \tfrac52$.
Row feasibility: $(p^{\mathsf T} A)_1 = \tfrac14 \cdot 4 + \tfrac34 \cdot 2 = \tfrac52 \ge t$ and $(p^{\mathsf T} A)_2 = \tfrac14 + \tfrac94 = \tfrac52 \ge t$.
Column feasibility: $(A q)_1 = 2 + \tfrac12 = \tfrac52 \le w$ and $(A q)_2 = 1 + \tfrac32 = \tfrac52 \le w$.
Equal bounds: $t = w = \tfrac52$. By the theorem, $v(A) = \tfrac52$ and both strategies are optimal. No other computation is needed.

## Exercises

**A1.** For $A = (3 \ \ -1)$ (week 9), give a certificate.

**A2.** Verify weak duality in the worked example for $p = (1, 0)$, $t = 1$ and $q = (0, 1)$, $w = 3$.

**B1.** In the worked example, take $p = (\tfrac12, \tfrac12)$ and $q = (1, 0)$. Find the best feasible $t$ and $w$ for these strategies. What do they prove about $v(A)$, and what do they not prove?

**B2.** $A = \begin{pmatrix} -1 & -1 \\ -1 & -1 \end{pmatrix}$. Show that the value is $-1$, give a certificate, and give its split form. Explain why a program that forced $t \ge 0$ would get this game wrong.

**B3.** Show that the set of $t$ for which some $p$ makes $(p, t)$ feasible is an interval $(-\infty, v(A)]$.

**C1.** Prove that if $(p, t)$ is optimal for row's program then $t = v(A)$ — every optimal solution, not only one constructed from the minimax theorem.

**C2.** Show that the split is not unique ($t = 2 - 3$ also gives $t = -1$), and that the objective and feasibility do not depend on which split is used.

## Solutions

**A1.** $p = (1)$, $t = -1$: feasibility $-1 \le 3$ and $-1 \le -1$. $q = (0, 1)$, $w = -1$: $(A q)_1 = -1 \le -1$. Equal bounds $-1$: the value is $-1$.

**A2.** Row: $(p^{\mathsf T} A) = (4, 1)$, both $\ge 1$. Column: $A q = (1, 3)$, both $\le 3$. Weak duality: $p^{\mathsf T} A q = 1$, and $1 \le 1 \le 3$.

**B1.** $p^{\mathsf T} A = (3, 2)$, so the best $t$ is 2. $A q = (4, 2)$, so the best $w$ is 4. They prove $2 \le v(A) \le 4$. They do not prove that either strategy is optimal, and indeed neither is: the value is $\tfrac52$, and $p$ guarantees only 2 while $q$ concedes up to 4.

**B2.** Every entry is $-1$, so every pair gives $-1$: $v = -1$. Certificate: $p = q = (\tfrac12, \tfrac12)$, $t = w = -1$; feasibility holds with equality in every constraint. Split: $t^+ = 0$, $t^- = 1$, and likewise for $w$. A program with $t \ge 0$ has no feasible point at all here, since $t \le -1$ is required; the split restores the feasible set exactly.

**B3.** If $(p, t)$ is feasible so is $(p, t')$ for every $t' \le t$. The largest feasible $t$ over all $p$ is $\max_p \min_j (p^{\mathsf T} A)_j = \underline v = v(A)$, which is attained. So the set is $(-\infty, v(A)]$.

**C1.** By part (ii) of the theorem a certificate $(q, w)$ with $w = v(A)$ exists; weak duality gives $t \le v(A)$. Optimality of $t$ and feasibility of $(p^\ast, v(A))$ give $t \ge v(A)$.

**C2.** Any split $t = a - b$ with $a, b \ge 0$ enters the program only through $a - b$, both in the objective and in every constraint, so feasibility and objective depend only on $t$. The canonical split $(\max(t, 0), \max(-t, 0))$ is the one with $\min(a, b) = 0$.

## Sources

- Bernhard von Stengel, arXiv:2205.11196v6, §2, Theorems 1–2 and displays (4)–(9) (the two programs, weak and strong duality, the value).
- Tim Roughgarden, CS261 Lecture 10 (2016), §1.4 (the row and column players' linear programs).

## Library pointers

- [Zero-sum value as a linear program](../von-neumann-s-minimax-theorem/zero-sum-value-as-a-linear-program.md), [row program feasibility](../von-neumann-s-minimax-theorem/is-row-lpfeasible.md) and [optimality](../von-neumann-s-minimax-theorem/is-row-lpoptimal.md), [column program feasibility](../von-neumann-s-minimax-theorem/is-col-lpfeasible.md) and [optimality](../von-neumann-s-minimax-theorem/is-col-lpoptimal.md), [the signed split](../von-neumann-s-minimax-theorem/split-lift.md), [its objective](../von-neumann-s-minimax-theorem/split-objective.md), [the row program's matrix](../von-neumann-s-minimax-theorem/row-lpmatrix.md).
- Lean names: `MathlibExt.GameTheory.ZeroSumLP.IsRowLPFeasible`, `MathlibExt.GameTheory.ZeroSumLP.IsColLPFeasible`, `MathlibExt.GameTheory.ZeroSumLP.splitLift`, [`MathlibExt.GameTheory.ZeroSumLP.isRowLPFeasible_splitLift`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L467), [`MathlibExt.GameTheory.ZeroSumLP.isColLPFeasible_splitLift`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L528), [`MathlibExt.GameTheory.ZeroSumLP.exists_isRowLPOptimal_isColLPOptimal`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L617), `MathlibExt.GameTheory.ZeroSumLP.IsRowLPOptimal.objective_eq`, and the strong duality theorem [`MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/Analysis/Convex/LinearProgrammingDuality.lean#L935) (stated for a feasible program bounded above).

- [`feasible_pair_equal_objectives_optimal`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/Analysis/Convex/LinearProgrammingCertificate.lean#L37).
- [`IsRowLPOptimal.objective_eq`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/GameTheory/ZeroSumLP.lean#L688).

- [`matrixGameValue_eq_of_certificate`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L822), [`oneRow_separated_bounds`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L205), [`oneRow_one_sided_bounds`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L228), [`oneRow_optimal_negative_part`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L247).

- [`rowObjective_le_colObjective`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L787), [`optimal_of_feasible_of_objective_eq`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L795), [`rowObjective_le_value`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L805), [`value_le_colObjective`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L813).

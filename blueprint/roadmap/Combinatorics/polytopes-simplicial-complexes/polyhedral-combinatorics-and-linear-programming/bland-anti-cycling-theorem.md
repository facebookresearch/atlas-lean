# Bland's anti-cycling theorem for the simplex method

Choosing the smallest eligible entering index and the smallest eligible leaving index at every simplex pivot prevents cycling, so the simplex method terminates in finitely many steps from any feasible basis.

Let $\max\{ c^\top x : A x = b,\; x \ge 0 \}$ be a standard-form linear program with $A \in \mathbb{R}^{m \times n}$ of full row rank $m$ ($0 \le m \le n$) and initial feasible basis $B_0$. Apply **Bland's rule** at each step:

1. If $\bar{c}_N \le 0$, stop (optimal). Otherwise choose the smallest index $j \in N$ with $\bar{c}_j > 0$.
2. If $d = A_B^{-1} A_j \le 0$, stop (unbounded). Otherwise choose the smallest index $i \in B$ attaining $\min_{k \in B,\, d_k > 0} \bar{b}_k / d_k$, and pivot to $B' = (B \setminus \{i\}) \cup \{j\}$.

Then no basis is visited twice, and the algorithm terminates after finitely many pivots with either an optimal basic feasible solution or an unboundedness certificate.

## Proof idea

Suppose for contradiction that a cycle of bases $B_0, B_1, \dots, B_k = B_0$ ($k \ge 1$) occurs. Every step in the cycle must be degenerate ($\theta = 0$) because the objective value is nondecreasing. Let $q$ be the largest index that enters (and hence leaves) the basis during the cycle. Consider the basis $B_r$ where $q$ leaves and an index $p < q$ enters, and the basis $B_s$ where $q$ enters. Let $y = (A_{B_s}^\top)^{-1} c_{B_s}$ be the dual vector at $B_s$, and let $w \in \mathbb{R}^n$ be the direction vector at $B_r$ ($w_p = 1$, $w_{B_r} = -d$, $w_k = 0$ elsewhere), which satisfies $A w = 0$. Evaluating $(c - A^\top y)^\top w = c^\top w = \bar{c}_p^{(r)} > 0$ forces some index $t$ to satisfy $\bar{c}_t^{(s)} w_t > 0$. Classify every coordinate $t \in \{1, \dots, n\}$: if $t$ stays basic throughout the cycle then $\bar{c}_t^{(s)} = 0$, and if $t$ stays nonbasic throughout the cycle then $w_t = 0$ (in particular every $t > q$ has $\bar{c}_t^{(s)} w_t = 0$). For $t = q$, we have $\bar{c}_q^{(s)} > 0$ and $w_q = -d_q < 0$, so $\bar{c}_q^{(s)} w_q < 0$. For any fickle index $t < q$ (which enters and leaves during the cycle, hence equals $0$ at every degenerate basic solution in the cycle, so $\bar{b}_t^{(r)} = 0$ when $t \in B_r$), Bland's choice of $q$ at $B_s$ gives $\bar{c}_t^{(s)} \le 0$; if $\bar{c}_t^{(s)} w_t > 0$ held, then $w_t < 0$, forcing $t \in B_r$ and $d_t = -w_t > 0$ with $\bar{b}_t^{(r)} = 0$, so $t < q$ would have tied for minimum ratio $0$ and been chosen to leave at $B_r$ ahead of $q$. Thus $\bar{c}_t^{(s)} w_t \le 0$ for all $t$, contradicting $(c - A^\top y)^\top w > 0$.

Derived here, not stated in the source: there are at most $\binom{n}{m}$ bases and none is visited twice, so the method terminates within $\binom{n}{m}$ pivots.

## Depends on

- [Simplex dictionary, reduced costs, and pivot step](simplex-dictionary-and-reduced-costs.md)
- [Simplex optimality, unboundedness, and improvement criteria](simplex-optimality-and-unboundedness-criteria.md)

## Proof depends on

- [Simplex dictionary, reduced costs, and pivot step](simplex-dictionary-and-reduced-costs.md)
- [Simplex optimality, unboundedness, and improvement criteria](simplex-optimality-and-unboundedness-criteria.md)

## Sources

- R. G. Bland, "New finite pivoting rules for the simplex method", *Mathematics of Operations Research* 2(2) (1977), 103–107, Theorem 1.1, <https://doi.org/10.1287/moor.2.2.103>
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 11 (§11.3), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>

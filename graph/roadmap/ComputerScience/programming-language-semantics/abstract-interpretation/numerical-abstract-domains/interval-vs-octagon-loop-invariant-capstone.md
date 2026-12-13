# Worked capstone: Interval versus Octagon invariant inference on a synchronized counter loop

On `x := 0; y := 0; while (x < 10) { x := x + 1; y := y + 1 }`, interval analysis with widening and narrowing yields $x \in [0, 10]$ and $y \in [0, +\infty]$ and fails to prove $y \le 10$ at exit, while Miné's octagon domain preserves $x = y$ across widening and proves $y = 10$ at exit after two ascending iterations and one narrowing step.

Consider the two-variable integer program `x := 0; y := 0; while (x < 10) { x := x + 1; y := y + 1 }` over $(x, y) \in \mathbb{Z}^2$, whose loop-head collecting functional is

$$
F(S) = \{(0, 0)\} \cup \{(x + 1,\, y + 1) \mid (x, y) \in S,\; x < 10\}.
$$

Its concrete least fixed point at the loop head is $\{(k, k) \mid 0 \le k \le 10\}$, so at loop exit ($x \ge 10$) the only reachable concrete state is $(10, 10)$, satisfying $y \le 10$.

1. **Non-relational Interval domain (loses $x = y$, fails to prove $y \le 10$).** In the [integer box domain](interval-abstract-domain-and-galois-connection.md) $\mathcal{I}(\mathbb{Z})^2$ with [sound interval arithmetic and guards](soundness-of-interval-arithmetic-and-guards.md) ($x < 10$ becomes $x \le 9$ over $\mathbb{Z}$), the abstract loop-head functional is $F^\sharp_{\mathcal{I}}(I_x, I_y) = ([0, 0], [0, 0]) \sqcup ((I_x \sqcap [-\infty, 9]) +^\sharp [1, 1],\, I_y +^\sharp [1, 1])$ (returning $([0, 0], [0, 0])$ if the guard meet is $\bot$). Starting from $X_0 = ([0, 0], [0, 0])$:
   - Step 1: $F^\sharp_{\mathcal{I}}(X_0) = ([0, 1], [0, 1])$, so standard widening gives $X_1 = X_0 \mathbin{\nabla} F^\sharp_{\mathcal{I}}(X_0) = ([0, +\infty],\, [0, +\infty])$.
   - Step 2: $F^\sharp_{\mathcal{I}}(X_1) = ([0, 10],\, [0, +\infty]) \sqsubseteq X_1$, so [ascending widening iteration](../../static-analysis/widening-and-narrowing/upward.md) terminates at $X_1$.
   - [Descending narrowing](../../static-analysis/widening-and-narrowing/downward.md): $Y_0 = X_1$, $Y_1 = Y_0 \mathbin{\Delta} F^\sharp_{\mathcal{I}}(Y_0) = ([0, 10],\, [0, +\infty])$, and $F^\sharp_{\mathcal{I}}(Y_1) = Y_1$. Intersecting $Y_1$ with the exit guard $x \ge 10$ gives $(x \in [10, 10],\, y \in [0, +\infty])$ (meaning $y \ge 0$ with no upper bound): the relation $x = y$ is lost, and $y \le 10$ cannot be proved.

2. **Miné's Octagon domain (proves $y = 10$ at exit after two ascending iterations plus one narrowing step).** Order the four signed forms $(0, 1, 2, 3) = (x^+, x^-, y^+, y^-)$ so entry $m_{i j}$ encodes $s_j - s_i \le m_{i j}$: $m_{0 1} \ge -2x$, $m_{1 0} \ge 2x$, $m_{2 3} \ge -2y$, $m_{3 2} \ge 2y$, $m_{2 0} \ge x - y$, $m_{0 2} \ge y - x$, $m_{1 2} \ge x + y$, and $m_{0 3} \ge -x - y$. All finite bounds appearing below are even integers, so [strong closure](../../static-analysis/sound-optimal-and-complete-abstractions/strong-closure-is-a-normal-form-for-octagons.md) and [tight closure](tight-closure-for-integer-octagons.md) coincide over both $\mathbb{Z}$ and $\mathbb{Q}$.
   - Entry $M_0^\bullet$ encodes $x = 0 \land y = 0$: every entry of the $4 \times 4$ matrix is $0$.
   - Step 1: Guard $x \le 9$, body increments $(x, y) \mapsto (x + 1, y + 1)$, and [octagon join](../../static-analysis/sound-optimal-and-complete-abstractions/union-and-intersection-of-octagons.md) with $M_0^\bullet$ give $F^\sharp_{\mathrm{Oct}}(M_0^\bullet)$ ($0 \le x = y \le 1$, $x + y \le 2$). Applying [octagon widening](../../static-analysis/sound-optimal-and-complete-abstractions/widening-of-octagons.md) $M_1 = M_0^\bullet \mathbin{\nabla} F^\sharp_{\mathrm{Oct}}(M_0^\bullet)$ sends only the strictly increasing entries ($m_{1 0}, m_{3 2}, m_{1 2}, m_{3 0}$) to $+\infty$ while preserving $x \ge 0$, $y \ge 0$, $x - y \le 0$, $y - x \le 0$, and $-x - y \le 0$.
   - Step 2: Intersecting $M_1$ with $x \le 9$ ($m_{1 0} \le 18$) and closing propagates $m_{3 2} \le 18$ (via $m_{0 2} = 0$) and $m_{1 2} \le 18$; the body shifts to $1 \le x = y \le 10$, and joining with $M_0^\bullet$ yields $F^\sharp_{\mathrm{Oct}}(M_1)$ encoding $0 \le x = y \le 10$ ($m_{1 0} = m_{3 2} = m_{1 2} = m_{3 0} = 20$). Since $F^\sharp_{\mathrm{Oct}}(M_1) \le M_1$ entrywise, ascending iteration terminates at iteration $2$ at $M_1$.
   - Narrowing and exit: One narrowing step $N_1 = M_1 \mathbin{\Delta} F^\sharp_{\mathrm{Oct}}(M_1)$ recovers the exact loop-head least fixed point $0 \le x = y \le 10$ ($F^\sharp_{\mathrm{Oct}}(N_1) = N_1$). The $4 \times 4$ matrices for $M_1$ and $N_1$ are

$$
M_1 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ +\infty & 0 & +\infty & 0 \\ 0 & 0 & 0 & 0 \\ +\infty & 0 & +\infty & 0 \end{pmatrix}, \qquad
N_1 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 20 & 0 & 20 & 0 \\ 0 & 0 & 0 & 0 \\ 20 & 0 & 20 & 0 \end{pmatrix}.
$$

Intersecting $N_1$ with the exit guard $x \ge 10$ ($m_{0 1} \le -20$) and closing yields $m_{0 1} = m_{2 3} = m_{0 3} = m_{2 1} = -20$ and $m_{1 0} = m_{3 2} = m_{1 2} = m_{3 0} = 20$ with $m_{2 0} = m_{0 2} = 0$, proving $x = 10$ and $y = 10$ (hence $y \le 10$) at loop exit.

## Depends on

- [Interval abstract domain and Galois insertion](interval-abstract-domain-and-galois-connection.md)
- [Soundness of interval arithmetic and comparison guards](soundness-of-interval-arithmetic-and-guards.md)
- [Tight closure is a normal form for integer octagons](tight-closure-for-integer-octagons.md)
- [Widening of octagons](../../static-analysis/sound-optimal-and-complete-abstractions/widening-of-octagons.md)
- [Guarded widening iteration reaches a sound bound](../../static-analysis/widening-and-narrowing/upward.md)
- [Narrowing improves a bound while retaining inductiveness](../../static-analysis/widening-and-narrowing/downward.md)

## Proof depends on

- [Soundness of interval arithmetic and comparison guards](soundness-of-interval-arithmetic-and-guards.md)
- [Tight closure is a normal form for integer octagons](tight-closure-for-integer-octagons.md)
- [Strong closure is a normal form for octagons](../../static-analysis/sound-optimal-and-complete-abstractions/strong-closure-is-a-normal-form-for-octagons.md)
- [Union and intersection of octagons](../../static-analysis/sound-optimal-and-complete-abstractions/union-and-intersection-of-octagons.md)
- [Widening of octagons](../../static-analysis/sound-optimal-and-complete-abstractions/widening-of-octagons.md)
- [Guarded widening iteration reaches a sound bound](../../static-analysis/widening-and-narrowing/upward.md)
- [Narrowing improves a bound while retaining inductiveness](../../static-analysis/widening-and-narrowing/downward.md)
- [Least-fixpoint soundness of abstract interpretation](../abs-lfp-sound.md)

## Sources

- A. Miné, "The octagon abstract domain", *Higher-Order and Symbolic Computation* 19(1):31–100, 2006, Sections 1, 5, and 6, <https://doi.org/10.1007/s10990-006-8609-1>
- P. Cousot and R. Cousot, "Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints", *Proceedings of the 4th ACM POPL*, 1977, pp. 238–252, Section 7, <https://doi.org/10.1145/512950.512973>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Sections 4.2 and 4.5, <https://doi.org/10.1561/2500000034>

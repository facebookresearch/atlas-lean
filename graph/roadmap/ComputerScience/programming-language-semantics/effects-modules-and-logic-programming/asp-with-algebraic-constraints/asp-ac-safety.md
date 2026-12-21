# Safety of ASP(AC) programs

An ASP(AC) program is **safe** when every rule passes two tests:

1. The weighted formula of each constraint is syntactically domain independent in its local variables.
2. Each global variable $X$ occurs in a positive body atom, or the positive body contains an equality $X =_{\mathcal R} \beta$ and $X$ occurs in no weighted formula in the body, including $\beta$.

The second alternative allows a rule to compute a new value for $X$, but not to use $X$ in its own defining expression.

**The local test.** Use the convention that global variables are parameters: a global variable in a weight position is treated as a semiring constant for this test. Write $F_U$ and $W_U$ for the least classes of ordinary and weighted formulas generated below, indexed by their sets $U$ of local variables. The test for a weighted formula with local variables $U$ is membership in $W_U$.

- Start $F$ with $\bot$ and atoms, indexed by the local variables they contain. Start $W$ with semiring constants and the formulas in $F$, keeping their indices.
- Double negation preserves the index in either class. For weights, negation here means $\alpha\to_{\mathcal R}0$, where $0$ is the additive identity. Additive and multiplicative inverses, when allowed, also preserve the index in $W$.
- Disjunction in $F$ and addition in $W$ require two operands with the same index $U$ and give index $U$.
- Conjunction in $F$ and multiplication in $W$ take operands of indices $V$ and $Z$ to index $V\cup Z$. There is a second way to form either expression: with a left operand of index $U$, the right operand may be any ordinary formula for conjunction, or any weighted formula for multiplication, whose local variables all lie in $U$. The result then has index $U$.

For example, $\neg q(Y)$ alone fails the test for $Y$, whereas $p(Y)\otimes\neg q(Y)$ passes by the last clause.

## Depends on

- [Answer set programs with algebraic constraints](asp-ac-programs.md)
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md)

## Proof depends on

None.

## Sources

- T. Eiter and R. Kiesel, [*ASP(AC): Answer Set Programming with Algebraic Constraints*](https://doi.org/10.1017/S1471068420000393), Theory and Practice of Logic Programming 20(6), 2020, p. 898, Definition 4 (weighted negation); pp. 900–901, Definitions 10–12 and Examples 4–6 (positive body and variable scopes); p. 905, Definitions 15 and 17 and Examples 11–12 (grammar, example and safety tests).
- Eiter and Kiesel, [supplement to the same article](https://www.cambridge.org/core/journals/theory-and-practice-of-logic-programming/article/asp-mathcal-a-mathcal-c-answer-set-programming-with-algebraic-constraints/BE331F83DA7FC84774F16D7C4D90610D#supplementary-materials-tab), §6.1, p. 23, proof of Theorem I (constant case).

# Answer set programs with algebraic constraints

An ASP(AC) program is a set of rules. A rule has one head, and its body lists positive and negated conditions:

$$
A \leftarrow B_1,\ldots,B_k,\neg C_1,\ldots,\neg C_m .
$$

Either list can be empty. Each of $A,B_i,C_j$ can be an atom or an algebraic constraint. As in the reduction in Theorem 23, a denial is written with $\bot$ as its head.

Fix semirings $\mathcal R_1,\ldots,\mathcal R_n$ with carriers $R_i$ inside a domain $D$. Each carrier has a strict total order. An atom applies a predicate to a tuple of domain elements or variables. A variable $x$ has a sort $s(x)\subseteq\{1,\ldots,n\}$ and ranges over $\bigcap_{i\in s(x)}R_i$, with empty intersection taken in $D$. In each rule containing $x$, its sort consists exactly of the indices for which it stands for a semiring value. An occurrence as a predicate argument alone does not impose a semiring sort.

For a chosen semiring $\mathcal R$ with operations $\oplus,\otimes$, an **algebraic constraint** compares a term $t$ (a value of the semiring or a variable ranging in its carrier) with a weighted formula $\alpha$:

$$
t\sim_{\mathcal R}\alpha .
$$

Here $\sim$ is one of $<,\le,=,\ge,>$ or the complement of one of these relations. The weighted formulas allowed in a rule are built as follows:

- Start with semiring values, variables ranging in the carrier, or ordinary formulas built from atoms and $\bot$ by $\land,\lor,\to$. Write $\neg F$ for $F\to\bot$.
- Combine weights by $\oplus$, $\otimes$ or weighted implication $\to_{\mathcal R}$. Allow $-\alpha$ when every element has an additive inverse and $\alpha^{-1}$ when all nonzero elements have multiplicative inverses.

There are no explicit quantifiers or nested constraints. A variable is **local** to a rule if all its occurrences there are inside weighted formulas. All other variables are **global** to that rule. A ground program has neither kind; non-ground syntax allows both.

## Depends on

- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md)

## Proof depends on

None.

## See also

- [Answer set programming](../../../databases/datalog/answer-set-programming/README.md)
- [Answer sets of normal programs with function symbols](../../../databases/datalog/answer-set-programming/answer-set-programs-with-function-symbols/answer-sets-of-normal-programs.md)

## Sources

- T. Eiter and R. Kiesel, [*ASP(AC): Answer Set Programming with Algebraic Constraints*](https://doi.org/10.1017/S1471068420000393), Theory and Practice of Logic Programming 20(6), 2020, pp. 897–900: equation (1) and Definitions 3, 4, 7 and 9–11 (syntax, sorts and scope); p. 907, proof of Theorem 23(ii) (denial notation).

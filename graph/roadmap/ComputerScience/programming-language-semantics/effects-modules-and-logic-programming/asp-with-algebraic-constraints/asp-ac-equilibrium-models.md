# Equilibrium models of ASP(AC) programs

An answer set of an ASP(AC) program $P$ is an **equilibrium model**. An interpretation is a set of ground atoms, possibly infinite. Take two interpretations $H\subseteq T$. The two worlds are here $h$ and there $t$, ordered by $h\le t$; their atom sets are $H$ and $T$, respectively. Write $(H,T)\models P$ for satisfaction of every rule at $h$. Then an interpretation $I$ is an equilibrium model precisely when

$$
(I,I)\models P
\quad\text{and}\quad
(J,I)\not\models P\text{ for every }J\subsetneq I.
$$

Only the here component varies in the second test. If $I$ is empty there is no smaller component to test.

**Truth at a world.** After substitution, an atom holds by membership in the world's atom set, and $\bot$ never holds. Conjunction requires both operands and disjunction at least one. At $w$, an implication $F\to G$ requires that at every $v\ge w$ where $F$ holds, $G$ holds as well. This includes $w$ itself.

**Weights.** In the semiring of a constraint, write $0,1$ for its additive and multiplicative identities. A value denotes itself and a variable takes its assigned value. An ordinary formula contributes $1$ if true at the current world and $0$ otherwise. Use the semiring operations for sums, ordered products and the available inverses, taking $0^{-1}=0$ when reciprocal syntax is available. The weight of $\alpha\to_{\mathcal R}\beta$ at $w$ is $1$ if, at every $v\ge w$, either $\alpha$ has weight zero or $\beta$ has nonzero weight; otherwise it is $0$.

**Rules.** For every assignment of the global variables in their sorts, read the rule as an implication from the conjunction of its body conditions to its head. The empty conjunction is true. In each constraint, prefix its weighted formula with a sum for each of its local variables. A sum over $x$ adds the values for those assignments of $x$ in its range that give nonzero weight. Empty support gives $0$ and infinite support leaves the sum undefined. With no local variables there is no summation. The comparison must hold against the resulting value at every $v\ge w$, not just at $w$.

**Undefined values.** The total pair must satisfy the program. For the proper-subset test, this page uses the paper's weak equilibrium convention: an undefined evaluation counts as non-satisfaction. In the strong variant it does not suffice to rule out the smaller pair.

## Depends on

- [Answer set programs with algebraic constraints](asp-ac-programs.md)
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md)

## Proof depends on

None.

## Sources

- T. Eiter and R. Kiesel, [*ASP(AC): Answer Set Programming with Algebraic Constraints*](https://doi.org/10.1017/S1471068420000393), Theory and Practice of Logic Programming 20(6), 2020, p. 897, Definitions 1–2 (truth and equilibrium); pp. 898–900, Definition 5, Figure 1 and Definition 7 with the paragraph following it (weights, comparisons and undefined sums); pp. 900–901, Definition 12 and Example 6 (scope of the sums and the universal quantifiers).

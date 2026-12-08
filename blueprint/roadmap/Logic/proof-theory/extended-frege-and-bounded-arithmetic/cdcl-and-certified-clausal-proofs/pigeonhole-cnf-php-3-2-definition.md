# The pigeonhole CNF formula PHP^3_2

The concrete pigeonhole CNF formula $\mathrm{PHP}^3_2$ encodes assigning $3$ pigeons to $2$ holes using $6$ propositional variables $x_{i,j}$ ($i \in \{1,2,3\}$, $j \in \{1,2\}$) and $9$ binary clauses, forming the $n = 2$ instance of the pigeonhole family $\mathrm{PHP}^{n+1}_n$.

For integers $m > n \ge 1$, the propositional pigeonhole principle formula $\mathrm{PHP}^m_n$ over $m \cdot n$ Boolean variables $\{x_{i,j} : 1 \le i \le m,\ 1 \le j \le n\}$ (where $x_{i,j} = \top$ asserts that pigeon $i$ occupies hole $j$) is the conjunction of $m$ pigeon clauses and $n \binom{m}{2}$ hole-exclusivity clauses.

**Definition ($\mathrm{PHP}^3_2$).** Setting $m = 3$ and $n = 2$, $\mathrm{PHP}^3_2$ is the $6$-variable, $9$-clause 2-CNF formula $F_0 = \{C_1, \dots, C_9\}$ given by the three pigeon clauses

$$
C_1 = (x_{1,1} \vee x_{1,2}), \qquad C_2 = (x_{2,1} \vee x_{2,2}), \qquad C_3 = (x_{3,1} \vee x_{3,2}),
$$

together with the three hole-$1$ exclusivity clauses and three hole-$2$ exclusivity clauses

$$
C_4 = (\neg x_{1,1} \vee \neg x_{2,1}), \qquad C_5 = (\neg x_{1,1} \vee \neg x_{3,1}), \qquad C_6 = (\neg x_{2,1} \vee \neg x_{3,1}),
$$

$$
C_7 = (\neg x_{1,2} \vee \neg x_{2,2}), \qquad C_8 = (\neg x_{1,2} \vee \neg x_{3,2}), \qquad C_9 = (\neg x_{2,2} \vee \neg x_{3,2}).
$$

Every truth assignment $\alpha : \{x_{i,j}\} \to \{\bot, \top\}$ falsifies at least one clause of $F_0$ (a map from $\{1, 2, 3\}$ to $\{1, 2\}$ cannot be injective), so $\mathrm{PHP}^3_2$ is unsatisfiable.

## Depends on

- [Satisfiability of a CNF formula](../../../propositional-logic/conjunctive-normal-form/cnfsat.md)

## Proof depends on

- [Satisfiability of a CNF formula](../../../propositional-logic/conjunctive-normal-form/cnfsat.md)

## Sources

- A. Haken, "The intractability of resolution", *Theoretical Computer Science* 39:297–308, 1985, [doi:10.1016/0304-3975(85)90144-6](https://doi.org/10.1016/0304-3975(85)90144-6) (Section 2: definition of $\mathrm{PHP}^{n+1}_n$, specialized here to $n = 2$).
- J. Krajíček, *Proof Complexity*, Cambridge University Press, 2019, [doi:10.1017/9781108242066](https://doi.org/10.1017/9781108242066) (Chapter 1, Section 1.5: CNF encoding of the pigeonhole principle).

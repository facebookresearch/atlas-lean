# Strong equivalence in ASP(AC) is equality of here-and-there models

Let $P$ and $Q$ be domain-independent ASP(AC) programs over a common signature. With strong equivalence taken over arbitrary domain-independent program extensions, including infinite ones, the following are equivalent:

- $P\equiv_s Q$.
- For every pair $H\subseteq T$ of sets of ground atoms, $(H,T)\models P$ if and only if $(H,T)\models Q$.

Satisfaction is evaluated at the lower world, where the true atoms are $H$; at the upper world they are $T$. The second test includes pairs with $H\subsetneq T$, not just total pairs $(T,T)$. The first uses the weak equilibrium convention for undefined evaluations. Neither the programs nor the sets of atoms need be finite.

## Depends on

- [Answer set programs with algebraic constraints](asp-ac-programs.md)
- [Equilibrium models of ASP(AC) programs](asp-ac-equilibrium-models.md)
- [Decision problems for safe ASP(AC) programs](asp-ac-decision-problems.md)

## Proof depends on

None.

## Sources

- T. Eiter and R. Kiesel, [*ASP(AC): Answer Set Programming with Algebraic Constraints*](https://doi.org/10.1017/S1471068420000393), Theory and Practice of Logic Programming 20(6), 2020, p. 906, §6, Definition 19 and Theorem 20 with the note on infinite contexts; pp. 899–900, discussion following Definition 7 (equilibrium conventions).
- Eiter and Kiesel, [supplement to the same article](https://www.cambridge.org/core/journals/theory-and-practice-of-logic-programming/article/asp-mathcal-a-mathcal-c-answer-set-programming-with-algebraic-constraints/BE331F83DA7FC84774F16D7C4D90610D#supplementary-materials-tab), §6.2, pp. 25–26, Theorem 20 (unrestricted contexts and the satisfaction test at the lower world).

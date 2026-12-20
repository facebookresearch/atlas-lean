# Strong equivalence is undecidable for safe ASP(AC) programs

No algorithm decides SE for finite safe ASP(AC) programs with variables allowed and efficiently encoded semirings. Given two such programs $P,Q$ over a common signature, the algorithm would have to halt and answer yes precisely when, for every program context $E$, the equilibrium models of $P\cup E$ and $Q\cup E$ coincide. The sets being compared may be empty, and the models need not be finite.

This remains undecidable when the only semiring is $(\mathbb N,+,\cdot,0,1)$ with its usual order. Here $\mathbb N$ starts at zero; the input convention for a weight or domain element $a$ is the binary code of $a+1$.

## Depends on

- [Answer set programs with algebraic constraints](asp-ac-programs.md)
- [Safety of ASP(AC) programs](asp-ac-safety.md)
- [Equilibrium models of ASP(AC) programs](asp-ac-equilibrium-models.md)
- [Decision problems for safe ASP(AC) programs](asp-ac-decision-problems.md)
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Strong equivalence in ASP(AC) is equality of here-and-there models](asp-ac-strong-equivalence.md)
- [Mortality of 3 × 3 integer matrices is undecidable](../../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/mortality-of-3-3-integer-matrices-is-undecidable.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## See also

- [Answer-set existence is undecidable for safe ASP(AC) programs](asp-ac-sat-undecidable.md)

## Sources

- T. Eiter and R. Kiesel, [*ASP(AC): Answer Set Programming with Algebraic Constraints*](https://doi.org/10.1017/S1471068420000393), Theory and Practice of Logic Programming 20(6), 2020, pp. 906–908, Definition 19 and Theorem 20 (equivalence), Theorem 23(ii) and its proof (SE by matrix mortality) and the following paragraph (natural numbers). See also [arXiv:2008.04008v1](https://arxiv.org/abs/2008.04008v1), pp. 13–14, Theorem 23(ii) and the following paragraph.
- Eiter and Kiesel, [supplement to the same article](https://www.cambridge.org/core/journals/theory-and-practice-of-logic-programming/article/asp-mathcal-a-mathcal-c-answer-set-programming-with-algebraic-constraints/BE331F83DA7FC84774F16D7C4D90610D#supplementary-materials-tab), pp. 28–30, Theorem 23(iii) and the paragraph after the proof of Corollary III (the two SE reductions; the natural-number one reduces from Diophantine equations over the natural numbers, by Matiyasevich's theorem).
- C. Choffrut and J. Karhumäki, [*Some decision problems on integer matrices*](https://www.numdam.org/item/10.1051/ita:2005007.pdf), RAIRO – Theoretical Informatics and Applications 39, 2005, §1, p. 125 (mortality in dimension three).

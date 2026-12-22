# Answer-set existence is undecidable for safe ASP(AC) programs

No algorithm decides SAT for finite safe ASP(AC) programs with variables allowed and efficiently encoded semirings. It would have to halt on every such program $P$ and answer yes exactly when $P$ has an equilibrium model, possibly infinite.

Undecidability holds even with just the fixed semiring $(\mathbb N,+,\cdot,0,1)$ in the usual order. Here $\mathbb N$ includes zero; as an input convention, use the binary expansion of $a+1$ for the code of $a$, both for weights and for domain elements. This is a hardness result for the general class and for this particular semiring, not a claim about each efficiently encoded semiring separately.

## Depends on

- [Answer set programs with algebraic constraints](asp-ac-programs.md)
- [Safety of ASP(AC) programs](asp-ac-safety.md)
- [Equilibrium models of ASP(AC) programs](asp-ac-equilibrium-models.md)
- [Decision problems for safe ASP(AC) programs](asp-ac-decision-problems.md)
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mortality of 3 × 3 integer matrices is undecidable](../../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/mortality-of-3-3-integer-matrices-is-undecidable.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Remarks

The source's claims beyond the statement above. For variable-free inputs over efficiently encoded semirings, SAT is $\Sigma_2^p$-complete, while checking a given interpretation and testing propositional strong equivalence are coNP-complete (Eiter and Kiesel, Theorem 22). For safe inputs with variables allowed, checking a given finite interpretation is in EXPTIME (Theorem 23(i)). Eiter and Kiesel give a decidable fragment for SAT (Definition 24 and the SAT part of Theorem 25). They require safety and computable semiring operations and comparisons, exclude value invention by constraints $X=_{\mathcal R}\alpha$, and require domain restriction of all head constraints. The latter have the form

$$
k\sim_{\mathcal R}\neg\neg\alpha\otimes(\alpha\to_{\mathcal R}\beta)\otimes\gamma,
$$

where $k$ is a semiring value, $\alpha,\beta$ are syntactically domain independent in the local variables and no atom in $\gamma$ contains a local variable.

## See also

- [Strong equivalence is undecidable for safe ASP(AC) programs](asp-ac-se-undecidable.md)

## Sources

- T. Eiter and R. Kiesel, [*ASP(AC): Answer Set Programming with Algebraic Constraints*](https://doi.org/10.1017/S1471068420000393), Theory and Practice of Logic Programming 20(6), 2020, pp. 906–908, §7, Theorems 22 and 23(i) (complexity in the remarks), Theorem 23(ii) and its matrix mortality reduction (SAT), the paragraph after its proof (natural numbers), Definition 24 and the SAT part of Theorem 25 (decidable fragment). See also [arXiv:2008.04008v1](https://arxiv.org/abs/2008.04008v1), pp. 13–14, Theorem 23(ii) and the following paragraph.
- Eiter and Kiesel, [supplement to the same article](https://www.cambridge.org/core/journals/theory-and-practice-of-logic-programming/article/asp-mathcal-a-mathcal-c-answer-set-programming-with-algebraic-constraints/BE331F83DA7FC84774F16D7C4D90610D#supplementary-materials-tab), pp. 28–30, Theorem 23(ii) and the paragraph after the proof of Corollary III (the two SAT reductions; the natural-number one reduces from Diophantine equations over the natural numbers, by Matiyasevich's theorem).
- C. Choffrut and J. Karhumäki, [*Some decision problems on integer matrices*](https://www.numdam.org/item/10.1051/ita:2005007.pdf), RAIRO – Theoretical Informatics and Applications 39, 2005, §1, p. 125 (mortality in dimension three), crediting M. S. Paterson, [*Unsolvability in 3 × 3 Matrices*](https://doi.org/10.1002/sapm1970491105), Studies in Applied Mathematics 49, 1970, pp. 105–107 (not read; unverified).
- Eiter and Kiesel, pp. 907 and 910, cite J. Cassaigne, V. Halava, T. Harju and F. Nicolas for matrix mortality, identifying the work as arXiv:1404.0644. Bibliographic reference: [*Tighter Undecidability Bounds for Matrix Mortality, Zero-in-the-Corner Problems, and More*](https://arxiv.org/abs/1404.0644v3), arXiv:1404.0644v3, 2014 (not read; unverified).

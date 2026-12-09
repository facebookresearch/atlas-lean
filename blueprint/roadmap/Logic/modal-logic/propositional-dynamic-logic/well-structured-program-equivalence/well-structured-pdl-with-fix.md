# Well-structured PDL with the fixed-point test

Fix a set of atomic programs and a set of atomic propositions. The programs and formulas of well-structured PDL with the fixed-point test are defined by simultaneous induction: the programs are built from the atomic programs by composition $p ; q$ and loops $\mathbf{while}\ \varphi\ \mathbf{do}\ p$, and the formulas are built from the atomic propositions and the constants $\mathsf{T}$ and $\mathsf{F}$ by the connectives $\neg$, $\land$, $\lor$ and $\rightarrow$, the modal operators $[p]\varphi$ and $\langle p \rangle \varphi$, and $\mathrm{fix}(p)$, for programs $p$ and formulas $\varphi$.

The formulas are interpreted in the relational models of PDL, the [PDL models](../propositional-dynamic-logic-pdl/model.md) $M$ with set of worlds $W$. A program $p$ denotes a relation $R_p \subseteq W \times W$ and a formula $\varphi$ a set of worlds, those at which it holds. An atomic program denotes its accessibility relation and an atomic proposition the worlds at which the valuation makes it true; $p ; q$ denotes the composite relation, first $R_p$ and then $R_q$; and $\mathbf{while}\ \varphi\ \mathbf{do}\ p$ denotes the relation of the [guarded while loop](../partial-correctness-and-loop-invariants-for-pdl/while-do.md) $(\varphi? ; p)^* ; (\neg \varphi)?$, with tests and iteration interpreted as for [PDL programs](../propositional-dynamic-logic-pdl/prog-rel.md). The constant $\mathsf{T}$ holds at every world and $\mathsf{F}$ at none, the connectives have their classical meaning, $[p]\varphi$ holds at $a$ when $\varphi$ holds at every $b$ with $(a, b) \in R_p$, $\langle p \rangle \varphi$ holds at $a$ when $\varphi$ holds at some such $b$, and $\mathrm{fix}(p)$ is the [fixed-point test](fixed-point-test.md) of $R_p$. A formula is *valid* over a class of models when it holds at every world of every model in the class.

## Depends on

- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Relation denoted by a PDL program](../propositional-dynamic-logic-pdl/prog-rel.md)
- [Guarded while loop in PDL](../partial-correctness-and-loop-invariants-for-pdl/while-do.md)
- [The fixed-point test](fixed-point-test.md)

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 2, p. 2 (the relational semantics and $\mathrm{fix}$), and Section 4, p. 5 (Theorem 4.1, which lists the connectives on propositions, program composition, while-do, the modal operators and $\mathrm{fix}$).

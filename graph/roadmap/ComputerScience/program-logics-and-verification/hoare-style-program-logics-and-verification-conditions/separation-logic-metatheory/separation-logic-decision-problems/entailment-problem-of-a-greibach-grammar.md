# Entailment problem of a binary Greibach grammar

A **binary Greibach grammar** is a [context-free grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
$G$ with terminals $0$ and $1$, start nonterminal $S$ and finitely many productions, each of the form

$$A_0 \to a A_1 \cdots A_n, \qquad a \in \{0, 1\}, \quad n \ge 0, \quad A_0, \dots, A_n \text{ nonterminals}.$$

In particular no production has an empty right-hand side, so $G$ does not generate the empty word.

Use the formulas and sets of inductive definitions of
[Progressing, connected and established entailment problems](progressing-connected-established-entailment.md) with record size
$\kappa = 2$. Take a predicate symbol of arity $4$, written $A$ again, for each nonterminal $A$ that is $S$ or occurs in a
production, and one more predicate symbol $T$ of arity $4$. Let $x$, $y$, $\hat 0$, $\hat 1$ be distinct variables; the last two
stand for the terminals. The set of inductive definitions $\mathcal{R}_G$ consists of the following rules, where the variables
$x_1, \dots, x_n$ and $z$ are existential and distinct from $x$, $y$, $\hat 0$, $\hat 1$:

- for each production $A_0 \to a A_1 \cdots A_n$ with $n \ge 1$,

    $$A_0(x, y, \hat 0, \hat 1) \Leftarrow x \mapsto (\hat a, x_1) * A_1(x_1, x_2, \hat 0, \hat 1) * \cdots * A_{n-1}(x_{n-1}, x_n, \hat 0, \hat 1) * A_n(x_n, y, \hat 0, \hat 1);$$

- for each production $A_0 \to a$, the rule $A_0(x, y, \hat 0, \hat 1) \Leftarrow x \mapsto (\hat a, y)$;
- for each $a \in \{0, 1\}$, the rules $T(x, y, \hat 0, \hat 1) \Leftarrow x \mapsto (\hat a, z) * T(z, y, \hat 0, \hat 1)$ and
  $T(x, y, \hat 0, \hat 1) \Leftarrow x \mapsto (\hat a, y)$.

The rules for $T$ are those of the productions $T \to 0T \mid 1T \mid 0 \mid 1$, which generate all nonempty binary words. The
**entailment problem of $G$** is

$$\hat 0 \not\approx \hat 1 * T(x, y, \hat 0, \hat 1) \;\vdash_{\mathcal{R}_G}\; S(x, y, \hat 0, \hat 1).$$

## Depends on

- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)
- [Context-free languages](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)

## Sources

- Mnacho Echenim, Radu Iosif and Nicolas Peltier, "Unifying Decidable Entailments in Separation Logic with Inductive
  Definitions", in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, pp. 183–199, Springer, 2021,
  <https://doi.org/10.1007/978-3-030-79876-5_11>; arXiv:2012.14361v2, <https://arxiv.org/abs/2012.14361v2> (the report version): the proof of Theorem 6 of
  that version.

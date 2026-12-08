# Diophantine sentences over the positive integers with prefix ∃∃∀∃ are undecidable

There is no algorithm that decides, for an arbitrary polynomial $f(u, v, x, y)$ with integer coefficients, whether the sentence $\exists u \, \exists v \, \forall x \, \exists y \; f(u, v, x, y) = 0$ holds with all variables ranging over the positive integers.

Let $\mathbb{N}_{>0} = \{1, 2, 3, \dots\}$ be the set of positive integers. For a polynomial $f \in \mathbb{Z}[u, v, x, y]$ consider the sentence

$$
\exists u \in \mathbb{N}_{>0} \; \exists v \in \mathbb{N}_{>0} \; \forall x \in \mathbb{N}_{>0} \; \exists y \in \mathbb{N}_{>0} \quad f(u, v, x, y) = 0 .
$$

**Theorem (Matiyasevich–Robinson).** There is no algorithm that decides, for an arbitrary $f \in \mathbb{Z}[u, v, x, y]$, whether this sentence is true.

Conventions: the quantifier prefix $\exists\exists\forall\exists$, with exactly four variables in this order, is fixed and the polynomial is the input; all variables range over the positive integers $\mathbb{N}_{>0}$, the domain of quantification in the source (Remark 4 of its introduction).

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is recognizable by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Expansion

By the undecidability of the halting problem there is a recursively enumerable set $A$ of nonnegative integers that is not recursive. Matiyasevich and Robinson show (Theorem 2 of their paper, from a Diophantine representation of the set as given by the DPRM theorem) that every recursively enumerable set of nonnegative integers is represented over the nonnegative integers by a formula $\exists b \, \exists c \, \forall f \, [f \le F(a, b, c) \Rightarrow W(a, b, c, f) > 0]$ with integer polynomials $F$ and $W$. Over the nonnegative integers this formula is equivalent to $\exists b \, \exists c \, \forall f \, \exists y \; (f - F - 1 - y)(W - 1 - y) = 0$, and substituting $u - 1$, $v - 1$, $x - 1$, $y - 1$ for the four variables turns it into a sentence of the stated form over the positive integers. Substituting each fixed $a$ into a representation of $A$ then shows that an algorithm deciding these sentences would decide membership in $A$; Jones's classification of quantifier prefixes over Diophantine equations records this case. A good expansion links a page for Theorem 2 of Matiyasevich and Robinson.

## Sources

- J. Maurice Rojas, *On the complexity of Diophantine geometry in low dimensions*, in: Proceedings of the 31st Annual ACM Symposium on Theory of Computing (STOC 1999), ACM, 1999, pp. 527–536, https://doi.org/10.1145/301250.301395, read in the copy arXiv:math/9811088v1, where the statement is recalled as established, with references to Matiyasevich and Robinson and to Jones, in the subsection "Dimensions One and Two" of the introduction, with quantifiers ranging over the positive integers by Remark 4 of the introduction.
- Yu. V. Matiyasevich and Julia Robinson, *Two universal 3-quantifier representations of recursively enumerable sets* (in Russian), in: Teoriya Algorifmov i Matematicheskaya Logika (volume dedicated to A. A. Markov), Vychislitel'nyi Tsentr Akademii Nauk SSSR, Moscow, 1974, pp. 112–123 (no DOI); read in the English translation arXiv:0802.1052v1, <https://arxiv.org/abs/0802.1052v1>: the representations (1) and (2) of its introduction and Theorem 2 (every recursively enumerable set of nonnegative integers is represented by a formula of the form (2)).
- J. P. Jones, *Classification of quantifier prefixes over Diophantine equations*, Z. Math. Logik Grundlag. Math. 27 (1981), no. 25–30, 403–410, https://doi.org/10.1002/malq.19810272504, cited beside the source above.

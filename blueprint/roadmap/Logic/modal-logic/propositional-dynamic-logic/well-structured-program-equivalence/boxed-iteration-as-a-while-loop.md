# Boxed iteration as a while loop

In a relational model with set of states $W$, let a program $x$ denote $R_x \subseteq W \times W$ and a formula $\alpha$ hold on $A \subseteq W$. Then $[x^*]\alpha$ and $[\mathbf{while}\ \alpha\ \mathbf{do}\ x]\mathsf{F}$ hold at the same states, where $\mathbf{while}\ \alpha\ \mathbf{do}\ x$ is the [guarded while loop](../partial-correctness-and-loop-invariants-for-pdl/while-do.md) $(\alpha? ; x)^* ; (\neg \alpha)?$. That is,

$$
\{a \in W \mid (a, b) \in R_x^* \rightarrow b \in A \text{ for all } b\} = \{a \in W \mid \text{no } b \text{ has } (a, b) \in (A? ; R_x)^* ; (W \setminus A)?\},
$$

where $R_x^*$ is the reflexive-transitive closure of $R_x$, $B?$ is the identity relation on a set $B$, and $;$ is relational composition.

## Depends on

- [Relation denoted by a PDL program](../propositional-dynamic-logic-pdl/prog-rel.md)
- [Guarded while loop in PDL](../partial-correctness-and-loop-invariants-for-pdl/while-do.md)

## Proof depends on

None.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 2, p. 3 ("expressions of the form $[x^*]\alpha$ are expressible in the language of well-structured programs (provided that $x$ and $\alpha$ are): as $[\mathtt{while}\ \alpha\ \mathtt{do}\ x]\mathsf{F}$").

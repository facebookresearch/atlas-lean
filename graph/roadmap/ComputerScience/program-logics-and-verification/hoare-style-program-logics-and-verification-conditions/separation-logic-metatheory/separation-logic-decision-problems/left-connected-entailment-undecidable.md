# Progressing, left-connected and established entailment is undecidable

Entailment in separation logic with inductive definitions is undecidable for problems whose rules are progressing and established on both sides and connected on the left side only, so connectivity of the right-hand side cannot be dropped from the decidable progressing, connected and left-established class.

**Theorem.** The following problem is undecidable: given an entailment problem $\phi \vdash_{\mathcal{R}} \psi$ (a quantifier-free formula $\phi$, a formula $\psi$ and a set of inductive definitions $\mathcal{R}$) that is progressing, left-connected and established, in the sense of [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md), decide whether $\phi \models_{\mathcal{R}} \psi$.

The record size $\kappa$ is a fixed parameter of the logic; the reduction in the source uses records with two fields ($\kappa = 2$).

## Depends on

- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Whether a context-free grammar generates every word is undecidable](../../../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-univ.md)
- [Heap rules for binary Greibach productions](greibach-grammar-heap-rules.md)
- [Heap rules for nonempty bit lists](nonempty-bit-list-heap-rules.md)

## Expansion

The reduction starts from the linked undecidability result for context-free universality. For a grammar $G$ over a finite alphabet $T$, the preprocessing uses decidability of $\epsilon\in L(G)$ and effective removal of the empty word: $T^*\subseteq L(G)$ holds exactly when $\epsilon\in L(G)$ and $T^+\subseteq L(G)$. To reduce positive-word universality to the binary alphabet, assign distinct binary blocks of a common positive length to the terminals and extend the encoding by concatenation. Take the union of the encoded positive language with the regular set of nonempty binary words that are not concatenations of codewords. The closure steps must yield a grammar effectively, and the resulting grammar must generate every nonempty binary word exactly when $G$ generates every nonempty word over $T$. The next step uses the effective existence of an equivalent Greibach normal form grammar $G'$ for the resulting language, which excludes $\epsilon$.

Take the union of the [heap rules for binary Greibach productions](greibach-grammar-heap-rules.md) and the [heap rules for nonempty bit lists](nonempty-bit-list-heap-rules.md), with disjoint predicate names, to obtain $\mathcal R$. For the start symbol $S$ of $G'$, the reduction uses

$$
b_0\not\approx b_1 * Q(x,y,b_0,b_1)\vdash_{\mathcal R}P_S(x,y,b_0,b_1).
$$

The rule-class check is that the rules on both sides are progressing and established and that the rules reachable from the left side are connected. The semantic check is that the displayed entailment is valid exactly when $\{0,1\}^+\subseteq L(G')$.

For comparison, Theorem 5 of arXiv:2012.14361v2 records that progressing, connected and left-established entailment is complete for doubly exponential time. The same section and Table 1 cite [7, Theorem 6] for undecidability when establishment is dropped even though progress and connectivity hold on both sides.

## Sources

- Mnacho Echenim, Radu Iosif and Nicolas Peltier, "Unifying Decidable Entailments in Separation Logic with Inductive Definitions", in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, pp. 183–199, Springer, 2021, <https://doi.org/10.1007/978-3-030-79876-5_11>; read in arXiv:2012.14361v2, <https://arxiv.org/abs/2012.14361v2> (the report version): Theorem 6 and its proof, and Table 1, of that version.

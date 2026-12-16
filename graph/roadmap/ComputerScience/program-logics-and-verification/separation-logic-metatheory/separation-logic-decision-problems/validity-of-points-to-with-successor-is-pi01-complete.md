# Validity in separation logic with points-to, zero and successor is Π⁰₁-complete

First-order logic over a finite heap on the natural numbers, with only equality, the points-to atom, zero and successor, and no separating conjunction or magic wand, has a $\Pi^0_1$-complete validity problem under its standard interpretation.

**The fragment $\mathrm{SL}_{\mathbb{N}}$ (Ito and Tatsuta).** Terms are $t ::= x \mid 0 \mid s(t)$ and formulas are

$$
A ::= t = t \mid t \hookrightarrow t \mid \neg A \mid A \wedge A \mid A \vee A \mid \exists x\, A \mid \forall x\, A.
$$

In the standard interpretation addresses and values are natural numbers, $0$ and $s$ denote zero and successor, a heap is a finite partial function $h : \mathbb{N} \rightharpoonup \mathbb{N}$, quantifiers range over $\mathbb{N}$, and $\sigma, h \models t_1 \hookrightarrow t_2$ holds iff $h(\sigma(t_1)) = \sigma(t_2)$. A formula is *valid* if $\sigma, h \models A$ for every variable assignment $\sigma$ and every heap $h$.

**Theorem (Ito and Tatsuta).** The set of valid $\mathrm{SL}_{\mathbb{N}}$ formulas is $\Pi^0_1$-complete; in particular validity of $\mathrm{SL}_{\mathbb{N}}$ formulas is undecidable.

Validity here is with respect to the standard interpretation over $\mathbb{N}$, not the usual separation logic validity that ranges over arbitrary sets of addresses. The fragment contains neither separating conjunction nor magic wand.

## Depends on

- [The arithmetical class Πₙ](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Model checking for $\mathrm{SL}_{\mathbb{N}}$ is decidable](model-checking-for-sl-n-is-decidable.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Variable assignment](../../../databases/conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/assign.md)

## Expansion

- Prove that every [$\Pi^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) set of natural numbers many-one reduces to the set of $\Pi^0_1$ sentences of [Peano arithmetic](../../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md) true in the standard model (used without proof in Ito and Tatsuta, 2026, Proposition 7.1).
- Define the translation $A \mapsto A^{\square\circ}$ from $\Pi^0_1$ formulas of Peano arithmetic to $\mathrm{SL}_{\mathbb{N}}$ formulas (Ito and Tatsuta, 2026, Definitions 4.4 and 5.2).
- Prove that a $\Pi^0_1$ formula $A$ of Peano arithmetic is valid in the standard model if and only if $A^{\square\circ}$ is valid in the standard interpretation of $\mathrm{SL}_{\mathbb{N}}$ (Ito and Tatsuta, 2026, Theorem 5.4).
- Prove that the translation $A \mapsto A^{\square\circ}$ is computable (used without proof in Ito and Tatsuta, 2026, Proposition 7.1).
- Prove that finite [variable assignments](../../../databases/conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/assign.md) and finite heaps can be coded computably by natural numbers (used without proof in Ito and Tatsuta, 2026, proof of Proposition 7.9, citing Shoenfield, 1967, Chapter 6).
- Prove that the complement of the [halting problem](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/halts.md) is a [$\Pi^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) set (used without proof in Ito and Tatsuta, 2026, proof of Corollary 5.5, citing Shoenfield, 1967).

## Sources

- Sohei Ito and Makoto Tatsuta, "Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic", Logical Methods in Computer Science 22(2), Article 22, 2026, <https://doi.org/10.46298/lmcs-22(2:22)2026>; Theorem 7.10 (main statement), Propositions 7.1, 7.8 and 7.9, Theorem 5.4 and Corollary 5.5, and the definition of $\mathrm{SL}_{\mathbb{N}}$ in Section 3 of arXiv:2507.00465v4 (the copy read), <https://arxiv.org/abs/2507.00465v4>.

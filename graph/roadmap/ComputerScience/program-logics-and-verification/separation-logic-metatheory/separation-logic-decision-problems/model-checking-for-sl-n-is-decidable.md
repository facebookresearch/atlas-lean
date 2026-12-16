# Model checking for $\mathrm{SL}_{\mathbb{N}}$ is decidable

Let $\mathrm{SL}_{\mathbb{N}}$ have terms $t ::= x \mid 0 \mid s(t)$ and formulas

$$
A ::= t = t \mid t \hookrightarrow t \mid \neg A \mid A \wedge A \mid A \vee A \mid \exists x\, A \mid \forall x\, A.
$$

Addresses and values are natural numbers, $0$ and $s$ denote zero and successor, and a heap is a finite partial function $h : \mathbb{N} \rightharpoonup \mathbb{N}$. Quantifiers range over $\mathbb{N}$. For a [variable assignment](../../../databases/conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/assign.md) $\sigma$, the points-to atom satisfies $\sigma,h\models t_1\hookrightarrow t_2$ if and only if $h(\sigma(t_1))=\sigma(t_2)$.

Given a formula $A$ of $\mathrm{SL}_{\mathbb{N}}$, the values $\sigma(x)\in\mathbb{N}$ for every free variable $x$ of $A$, and a finite heap $h$ specified by its finite graph, it is [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether $\sigma,h\models A$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Variable assignment](../../../databases/conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/assign.md)

## Proof depends on

None.

## Expansion

- Prove that the first-order theory of the natural numbers with zero, successor and equality is decidable (used without proof in Ito and Tatsuta, 2026, arXiv:2507.00465v4, Section 7, citing Presburger, 1929).

## Sources

Sohei Ito and Makoto Tatsuta, Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic, Logical Methods in Computer Science 22(2), Article 22, 2026, <https://doi.org/10.46298/lmcs-22(2:22)2026>: Proposition 7.8, Definition 7.2 and Section 7; arXiv:2507.00465v4, <https://arxiv.org/abs/2507.00465v4>.
- arXiv:2507.00465v4 (2026), read; published as *Logical Methods in Computer Science* 22(2), Article 22, 2026.

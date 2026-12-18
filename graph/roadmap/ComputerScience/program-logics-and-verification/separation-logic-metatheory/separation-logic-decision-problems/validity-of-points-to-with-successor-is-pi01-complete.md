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
- [Peano arithmetic](../../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md)
- [Halting of a code on an input](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/halts.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Hardness: a translation $A \mapsto A^{\square\circ}$ maps each $\Pi^0_1$ sentence of Peano arithmetic to an $\mathrm{SL}_{\mathbb{N}}$ formula that is valid exactly when $A$ is true in the standard model; addition and multiplication are not available, so the translated formula refers to an operation table for addition, multiplication and inequality kept in the heap, guarded by a table heap condition. Truth of $\Pi^0_1$ sentences of arithmetic is $\Pi^0_1$-complete. The paper also gives a second undecidability proof from Trakhtenbrot's theorem on validity in all finite structures. Membership: model checking, deciding $\sigma, h \models A$ for a given assignment and finite heap, is decidable (Proposition 7.8), so validity, a universal statement over all assignments and heaps, is in $\Pi^0_1$. A good expansion links pages for the $\Pi^0_1$-completeness of truth of $\Pi^0_1$ sentences of arithmetic, for the correctness of the translation $A \mapsto A^{\square\circ}$, and for the decidability of model checking (Proposition 7.8 of the source).

- Define the normal-form translation $(\cdot)^\square$: for a $\Pi^0_1$ formula $A \equiv \forall x\, B$ of [Peano arithmetic](../../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md) where $B$ has only bounded quantifiers, $A^\square \equiv \forall x\, B'$, with $B'$ the normal form of $B$ produced by Proposition 5.1 (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Definition 5.2, p. 22:21).
- Define the table heap condition $H$ and formulas $\mathrm{Add}$, $\mathrm{Mult}$ and $\mathrm{Ineq}$ of $\mathrm{SL}_{\mathbb{N}}$ (tags $0$, $1$, $2$ with argument/result offset $3$) and the clause-by-clause translation $(\cdot)^\circ$ of normal formulas into $\mathrm{SL}_{\mathbb{N}}$, setting $A^{\square\circ} = (A^\square)^\circ$ (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Definition 4.2, pp. 22:5–22:6, and Definition 4.4, p. 22:9).
- Prove that the translation preserves truth in both directions: a $\Pi^0_1$ formula $A$ of [Peano arithmetic](../../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md) holds in $\mathbb{N}$ exactly when $A^{\square\circ}$ holds for every variable assignment and every heap (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Theorem 5.4, p. 22:21).
- Prove that finite variable assignments (restricted to the free variables of $A$) and finite heaps can be coded computably as natural numbers by pairing and sequence coding, turning [Model checking for $\mathrm{SL}_{\mathbb{N}}$ is decidable](model-checking-for-sl-n-is-decidable.md) into a $\Pi^0_1$ characterization of validity (Ito and Tatsuta, 2026, arXiv:2507.00465v4, proof of Proposition 7.9, p. 22:27).
- Prove that the complement of the [halting problem](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/halts.md) is expressible as a $\Pi^0_1$ arithmetic predicate, so undecidability of $\mathrm{SL}_{\mathbb{N}}$ validity follows from [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md) (Ito and Tatsuta, 2026, arXiv:2507.00465v4, proof of Corollary 5.5, p. 22:21).
- Find a source for the computability of the translation $A \mapsto A^{\square\circ}$.

## Sources

- Sohei Ito and Makoto Tatsuta, "Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic", Logical Methods in Computer Science 22(2), Article 22, 2026, <https://doi.org/10.46298/lmcs-22(2:22)2026>; Theorem 7.10 (main statement), Propositions 7.1, 7.8 and 7.9, Theorem 5.4 and Corollary 5.5, and the definition of $\mathrm{SL}_{\mathbb{N}}$ in Section 3 of arXiv:2507.00465v4 (the copy read), <https://arxiv.org/abs/2507.00465v4>.
- Sohei Ito and Makoto Tatsuta, "Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic", *Logical Methods in Computer Science* 22(2), Article 22, 2026, pp. 22:1–22:30, <https://doi.org/10.46298/lmcs-22(2:22)2026>; read as [arXiv:2507.00465v4](https://arxiv.org/pdf/2507.00465v4.pdf) (published LMCS overlay PDF SHA-256 `93f8c1332e32bc1ead0e539cf03dfb566138a6f818415a707acb230bdc3221c5`): Definitions 4.2 & 4.4 (pp. 22:5–22:6, 22:9), Definition 5.2 & Theorem 5.4 & Corollary 5.5 (p. 22:21), Propositions 7.1, 7.8–7.9 & Theorem 7.10 (pp. 22:24–22:27).

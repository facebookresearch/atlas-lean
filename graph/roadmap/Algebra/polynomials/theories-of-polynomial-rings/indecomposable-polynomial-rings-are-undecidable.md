# Polynomial rings over indecomposable rings have undecidable theories

If a commutative ring R with 0 ≠ 1 has no idempotents other than 0 and 1, then every polynomial ring over R, in any nonempty set of variables, has an undecidable first-order theory in the language of rings, by one computable translation of sentences that works for all of them, and the ring of integers has a finite-dimensional interpretation without parameters in it.

Let $R$ be a commutative ring with identity, with $0 \ne 1$, that is *indecomposable*: its only idempotents are $0$ and $1$. Let $X$ be a nonempty set of indeterminates and $S = R[X]$ the polynomial ring, viewed as a structure for the language $(0, 1, +, \cdot)$ of rings. $R[X]$ is indecomposable exactly when $R$ is.

**Theorem (Barone–Caro-Montoya–Naziazeno).** For every indecomposable commutative ring $R$ with identity and $0 \ne 1$ and every nonempty set $X$ of indeterminates:

1. there is one computable map $\varphi \mapsto \hat\varphi$ from sentences about the structure $(\mathbb{Z}^+, +, \mid)$ to sentences of the language of rings such that $R[X] \models \hat\varphi$ if and only if $(\mathbb{Z}^+, +, \mid) \models \varphi$, for every sentence $\varphi$ and every such $R$ and $X$ (a uniform translation of sentences, Definition 1.2 of the source, built from fixed formulas); since the theory of $(\mathbb{Z}^+, +, \mid)$ is undecidable (Proposition 1.4 of the source), the theory $\operatorname{Th}(R[X])$ of $R[X]$ in the language of rings is undecidable;
2. the structure $(\mathbb{Z}, +, \times)$ has an $n$-dimensional interpretation in $R[X]$ for some $n \ge 1$, given by formulas of the language of rings without parameters (Definition 1.1 of the source); the interpretations the source gives are uniform on each of certain subclasses whose union is the whole class (Theorem 3.2); the source gives no single interpretation uniform on the whole class, and does not rule one out.

Conventions: $R$ need not be reduced; $0 \ne 1$ is needed, since for the zero ring $R[X]$ has one element and a decidable theory, and the source rests on the companion paper, whose rings are all nonzero (its Section 2); no parameters are allowed in sentences. The reduced case in one variable is the linked theorem.

## Depends on

- [Commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Predicates decidable by a single-tape Turing machine](../../../TheoryOfComputation/turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/single-tape-decidable.md)

## Proof depends on


- [Polynomial rings over reduced indecomposable rings have undecidable theories](reduced-indecomposable-polynomial-rings-are-undecidable.md)
- [Reduction modulo the nilradical commutes with forming polynomial rings](polynomial-ring-reduction.md)
- [The nilradical of a polynomial ring is uniformly definable](uniform-polynomial-nilradical.md)
- [A definable ideal yields a one-dimensional interpretation of its quotient](interpretation-of-definable-quotients.md)

## Expansion

- Complete the reduction by proving that quotienting by the nilradical preserves indecomposability (Lemma 3.4(c)). The proof also uses the fact that adding a nilpotent to a unit gives a unit (Lemma 3.4(a)), which enters the polynomial-ring unit and nilradical arguments as well.
- For clause 1, compose the computable sentence translation from the quotient interpretation with the uniform reduced-case translation (Theorem 3.3), accounting for arbitrary nonempty sets of variables when using the linked one-variable theorem. Record the undecidability of $(\mathbb Z^+,+,\mid)$ from Proposition 1.4.
- For clause 2, account for the two-dimensional interpretations of $(\mathbb Z^+,\le,\mid)$ in univariate polynomial rings over fields of positive characteristic (Theorem 2.5) and of $(\mathbb Z^+,+,\mid)$ over reduced indecomposable nonfield coefficient rings (Proposition 2.10, which invokes the companion paper). Account also for the extension to univariate polynomial rings over fields with an element of infinite multiplicative order (Theorem 2.11). Compose with the interpretations of $(\mathbb Z,+,\times)$ in the two positive-integer structures (Proposition 1.4). Explain why the subclasses cover all reduced cases, including regrouping variables when there is more than one, and transfer the subclass interpretations through the nilradical quotient as in Sections 3.1–3.3. This does not assert a single interpretation uniform over the entire class.

## Sources

- Marco Barone, Nicolás Caro-Montoya and Eudes Naziazeno, *Undecidability of indecomposable polynomial rings*, Archive for Mathematical Logic 64 (2025), no. 1–2, 185–203 (published online 2024), https://doi.org/10.1007/s00153-024-00936-3; read as arXiv:2304.02165v2, where both clauses are the conclusion of Section 3.3 (from Theorems 3.2 and 3.3, Lemma 3.4 and Proposition 3.5), with interpretations and uniform translations as in Definitions 1.1 and 1.2, and the indecomposability criterion recalled in Section 1.1.

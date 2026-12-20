# Axiomatic binary logical relations and data refinement

In an axiomatic categorical setting—a cartesian closed fibration $p : \mathcal{E} \to \mathcal{C} \times \mathcal{C}$ of binary relations equipped with relational lifting for computational monads—every definable program preserves binary logical relations, providing a general soundness theorem for data refinement across language paradigms.

Let $\mathcal{C}$ be a cartesian closed category modeling a programming language (optionally with a strong monad $T$ for computational effects), and let $p : \mathcal{E} \to \mathcal{C} \times \mathcal{C}$ be a fibration of binary relations over $\mathcal{C}$ that preserves finite products, exponentials, and (via $\top\top$-lifting) the monad $T$. Given two interpretations $\llbracket - \rrbracket_1, \llbracket - \rrbracket_2$ of an abstract data type's base sort and operations, suppose there exists a relation $R \in \mathcal{E}$ over $(\llbracket A \rrbracket_1, \llbracket A \rrbracket_2)$ preserved by every operation of the abstract data type.

Then by structural induction (the axiomatic Fundamental Lemma), every closed client program $M$ of observable ground type evaluates to related—hence identical—observable results under both implementations:

$$(\llbracket M \rrbracket_1, \llbracket M \rrbracket_2) \in \mathrm{Eq}_{\mathrm{obs}},$$

justifying sound data refinement uniformly for pure functional, effectful, and stateful languages.

## Depends on

- [Fundamental](../relational-parametricity-for-pure-system-f/fundamental.md)

## Proof depends on

- [Fundamental](../relational-parametricity-for-pure-system-f/fundamental.md)

## Sources

- C. Hermida, *Fibrations, Logical Predicates and Indeterminates*, PhD thesis, University of Edinburgh, 1993, [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/14987), Chapters 3–5.
- S. Katsumata, "A Semantic Formulation of TT-Lifting and Logical Predicates for Computational Metalanguage", *Proceedings of CSL 2005*, LNCS 3634, Springer, 2005, pp. 87–102, [DOI 10.1007/11538363_8](https://doi.org/10.1007/11538363_8), Sections 3–4.

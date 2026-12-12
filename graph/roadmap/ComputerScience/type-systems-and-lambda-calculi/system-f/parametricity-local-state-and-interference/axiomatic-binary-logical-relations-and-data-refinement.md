# Axiomatic binary logical relations and data refinement

In an axiomatic categorical setting—a cartesian closed fibration $p : \mathcal{E} \to \mathcal{C} \times \mathcal{C}$ of binary relations equipped with relational lifting for computational monads—every definable program preserves binary logical relations, providing a general soundness theorem for data refinement across language paradigms.

Let $\mathcal{C}$ be a cartesian closed category modeling a programming language (optionally with a strong monad $T$ for computational effects), and let $p : \mathcal{E} \to \mathcal{C} \times \mathcal{C}$ be a fibration of binary relations over $\mathcal{C}$ that preserves finite products and exponentials, together with a chosen lifting $\dot T$ of the monad $T$ to $\mathcal{E}$, for example by $\top\top$-lifting. Given two interpretations $\llbracket - \rrbracket_1, \llbracket - \rrbracket_2$ of an abstract data type's base sort and operations, suppose there exists a relation $R \in \mathcal{E}$ over $(\llbracket A \rrbracket_1, \llbracket A \rrbracket_2)$ preserved by every operation of the abstract data type, where effectful operations are related through $\dot T$. Suppose also that the relation at every observable ground type, and its lifting at computations of observable type, is contained in equality, and that the two interpretations of every other primitive of the language send related arguments to related results, through $\dot T$ where they are effectful. In a language with recursion this includes the recursion operation, and the relations at the types where it is used must be admissible, that is, relate the two least elements and be closed under suprema of increasing sequences. The condition on observable types is needed: the total relation relates true and false.

Then by structural induction (the axiomatic Fundamental Lemma), every client program $M$ of observable ground type over the signature of the abstract data type, that is, with no free variables other than the operations of the signature, has related interpretations under both implementations. If $M$ is pure and total, its two observable results are related, hence identical:

$$(\llbracket M \rrbracket_1, \llbracket M \rrbracket_2) \in \mathrm{Eq}_{\mathrm{obs}},$$

where $\mathrm{Eq}_{\mathrm{obs}}$ is equality at the observable type. If $M$ is effectful, its two interpretations are computations related by the lifted relation $\dot T$ at the observable type; this does not say that either of them returns a result. In the partiality monad, for example, two divergent interpretations are related if the lifting relates the divergent computation to itself; that the lifting is contained in equality does not decide this. Under these assumptions this justifies sound data refinement uniformly for pure functional, effectful, and stateful languages.

## Depends on

- [Fundamental](../relational-parametricity-for-pure-system-f/fundamental.md)

## Proof depends on

- [Fundamental](../relational-parametricity-for-pure-system-f/fundamental.md)

## Sources

- C. Hermida, *Fibrations, Logical Predicates and Indeterminates*, PhD thesis, University of Edinburgh, 1993, [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/14987), Chapters 3–5.
- S. Katsumata, "A Semantic Formulation of TT-Lifting and Logical Predicates for Computational Metalanguage", *Proceedings of CSL 2005*, LNCS 3634, Springer, 2005, pp. 87–102, [DOI 10.1007/11538363_8](https://doi.org/10.1007/11538363_8), Sections 3–4.

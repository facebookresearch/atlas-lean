# Curry–Howard correspondence for implicational logic

Natural-deduction derivations in intuitionistic implicational logic correspond to terms of the simply typed lambda calculus. A derivation of $A$ whose undischarged assumptions are labelled $x_1 : A_1, \dots, x_n : A_n$ translates to a term $t$ with $x_1 : A_1, \dots, x_n : A_n \vdash t : A$: an assumption becomes a variable, implication introduction discharging $x : B$ becomes the abstraction $\lambda x^B.\, t$, and implication elimination becomes application. Conversely every typed term determines such a derivation, and the two translations are mutually inverse, up to renaming of assumption labels and bound variables, preserving the context and the conclusion. Under this correspondence the elimination of an introduction immediately followed by an elimination is $\beta$-reduction, so normal derivations correspond to normal terms.

## Background

- [Typed terms give natural-deduction derivations](typed-terms-give-natural-deduction-derivations.md): derivability of the type from the set of hypotheses, which forgets assumption labels and multiplicity and so cannot be inverted

## Depends on

- [Implicational propositions](curry-howard-correspondence-for-the-simply-typed/is-imp-prop.md)
- [Simple types as implicational propositions](curry-howard-correspondence-for-the-simply-typed/to-prop.md)

## Proof depends on

- [From typed terms to labeled implicational derivations](../term-to-labeled-derivation.md)
- [From labeled implicational derivations to typed terms](../labeled-derivation-to-term.md)
- [The labeled implicational translations are mutually inverse](../labeled-translations-are-inverse.md)
- [Implication-detour contraction corresponds to beta contraction](../implication-detours-and-beta.md)

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989, Chapter 3, "The Curry-Howard isomorphism", <https://www.paultaylor.eu/stable/prot.pdf>
- P. Wadler, "Propositions as types", *Communications of the ACM* 58(12):75–84, 2015, <https://homepages.inf.ed.ac.uk/wadler/papers/propositions-as-types/propositions-as-types.pdf>
- W. A. Howard, "The formulae-as-types notion of construction", in *To H. B. Curry: Essays on Combinatory Logic, Lambda Calculus and Formalism*, Academic Press, 1980

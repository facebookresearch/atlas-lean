# Reflection of translated dyadic sequents in System F

Consider a restricted dyadic sequent $\phi_1,\ldots,\phi_n\vdash\bot$ in a language with binary relation symbols and falsity. Write $\bar\phi$ for Pistone and Tranchini’s type translation: binary atoms are encoded by their predicate types, implication becomes an arrow, and each universal quantifier introduces its guard prefix. In particular $\bar\bot$ is the distinguished type variable $\spadesuit$.

If, for distinct term variables $x_1,\ldots,x_n$ and some term $t$, the judgment

$$
 x_1:\bar\phi_1,\ldots,x_n:\bar\phi_n\ \vdash t:\spadesuit
$$

is derivable in **full System F**, then the original sequent is provable in dyadic intuitionistic logic. The term context in this hypothesis contains only the translated assumptions. This is the reflection direction for the restricted sequents, not preservation for arbitrary conclusions.

## Depends on

- [Restricted sequents of dyadic intuitionistic logic](dyadic-sequents.md)
- [Encoding a binary predicate as a System F type](dyadic-atom-encoding.md)
- [Guard types for translating a first-order quantifier](quantifier-guards.md)
- [Curry-style System F](../../curry-style-system-f/curry-style-system-f.md)

## Proof depends on

The source invokes Sørensen and Urzyczyn’s reflection theorem for the embedding into full System F (Theorem 11.6.14).

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §3, Theorem 2, p. 27:7, citing M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, Elsevier, 2006, Theorem 11.6.14. The binary atoms used here are those given by the displayed translation.

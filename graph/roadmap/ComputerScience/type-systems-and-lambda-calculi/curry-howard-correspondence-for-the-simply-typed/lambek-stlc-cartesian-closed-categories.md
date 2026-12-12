# Lambek's correspondence: equivalence between simply typed lambda calculi and Cartesian closed categories

The simply typed $\lambda$-calculus with binary products and unit type up to $\beta\eta$-equivalence is canonically equivalent to the theory of small Cartesian closed categories, extending Curry–Howard from logic and computation to category theory.

**Theorem (Lambek, 1980; Lambek and Scott, 1986).** Let $\mathbf{STLC}_{\beta\eta}$ be the category of typed $\lambda$-theories with product types $A \times B$, unit type $1$, and function types $A \to B$ (satisfying $\beta$ and $\eta$ equations for both functions and products, with translations preserving types and terms up to $\beta\eta$-equality), and let $\mathbf{CCC}$ be the category of small Cartesian closed categories with strict CCC-functors. Then there are functors

$$
\mathcal{C} : \mathbf{STLC}_{\beta\eta} \to \mathbf{CCC}, \qquad \mathcal{L} : \mathbf{CCC} \to \mathbf{STLC}_{\beta\eta}
$$

(assigning to a $\lambda$-theory its syntactic classifying category $\mathcal{C}(T)$ and to a Cartesian closed category $\mathbf{D}$ its internal language $\mathcal{L}(\mathbf{D})$) that form an equivalence of categories: $\mathcal{C}(\mathcal{L}(\mathbf{D})) \simeq \mathbf{D}$ and $\mathcal{L}(\mathcal{C}(T)) \cong T$.

## Depends on

- [Intrinsically typed terms of the extended simply typed lambda calculus](../extended-simply-typed-lambda-calculus/intrinsically-typed-lambda-calculus-with-unit-pr/tm.md)
- [Types of the extended simply typed lambda calculus](../extended-simply-typed-lambda-calculus/intrinsically-typed-lambda-calculus-with-unit-pr/ty.md)

## Proof depends on

- [Intrinsically typed terms of the extended simply typed lambda calculus](../extended-simply-typed-lambda-calculus/intrinsically-typed-lambda-calculus-with-unit-pr/tm.md)
- [Types of the extended simply typed lambda calculus](../extended-simply-typed-lambda-calculus/intrinsically-typed-lambda-calculus-with-unit-pr/ty.md)

## Expansion

Formalize simply typed $\lambda$-theories with finite products, unit type, and full $\beta\eta$ equational deduction (including surjective pairing and unit $\eta$). Construct: (1) the syntactic category $\mathcal{C}(T)$ whose objects are types and whose morphisms $A \to B$ are $\beta\eta$-equivalence classes of terms $x : A \vdash t : B$ under substitution composition, verifying finite products and exponential adjunctions $\mathrm{Hom}(C \times A, B) \cong \mathrm{Hom}(C, A \to B)$; (2) the internal $\lambda$-language $\mathcal{L}(\mathbf{D})$ of any small CCC $\mathbf{D}$; and (3) the natural isomorphisms/equivalences showing soundness, completeness, and equivalence of the two categories.

## Sources

- J. Lambek, "From λ-calculus to Cartesian closed categories", in *To H. B. Curry: Essays on Combinatory Logic, Lambda Calculus and Formalism* (J. P. Seldin and J. R. Hindley, eds.), Academic Press, 1980, 375–402.
- J. Lambek and P. J. Scott, *Introduction to Higher Order Categorical Logic*, Cambridge Studies in Advanced Mathematics 7, Cambridge University Press, 1986.

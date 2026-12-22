# Lambek's equivalence: simply typed $\lambda$-calculi and Cartesian closed categories

Typed $\lambda$-calculi with unit, binary products, and function types under $\beta\eta$-equality correspond functorially to Cartesian closed categories, forming the categorical formulation of the Curry–Howard–Lambek correspondence.

**Theorem (Lambek, 1980; Lambek and Scott, 1986, Part I, §§10–11, Theorem 11.3).** Let $\mathbf{CCC}$ denote the category of small Cartesian closed categories equipped with *chosen* terminal object $1$, binary products $(A \times B, \pi_1, \pi_2, \langle -, - \rangle)$, and exponentials $(B^A, \mathrm{eval}, \mathrm{curry})$, with *strict* Cartesian closed functors (preserving the chosen structure on the nose) as morphisms. Let $\mathbf{Typed}\lambda$ denote the category of simply typed $\lambda$-calculi with unit, binary products, and function types—each equipped with a $\beta\eta$-congruence relation on typed terms, with terms of each type taken modulo that congruence—and whose morphisms are translations: maps on types that commute with $1$, $\times$, and $\to$, together with maps on term equivalence classes that preserve variables and term constructors.

There exist functors:

1. (**Syntactic category**) $C : \mathbf{Typed}\lambda \to \mathbf{CCC}$, sending a calculus $\mathcal{T}$ to its classifying Cartesian closed category $C(\mathcal{T})$ whose objects are the types of $\mathcal{T}$ and whose morphisms $A \to B$ are $\beta\eta$-equivalence classes of terms $x : A \vdash t : B$ (with identity $x : A \vdash x : A$ and composition given by capture-avoiding substitution).
2. (**Internal language**) $L : \mathbf{CCC} \to \mathbf{Typed}\lambda$, sending a Cartesian closed category $\mathcal{D}$ to its internal $\lambda$-calculus $L(\mathcal{D})$ whose types are the objects of $\mathcal{D}$ and whose terms of type $A$ in context $\bar{x}$ are morphisms $1 \to A$ in the polynomial category $\mathcal{D}[\bar{x}]$ (which are already equivalence classes under the CCC equations).

Then $C \dashv L$ forms an adjunction whose counit $\varepsilon_{\mathcal{D}} : C(L(\mathcal{D})) \xrightarrow{\sim} \mathcal{D}$ is a strict isomorphism in $\mathbf{CCC}$ (via functional completeness, identifying $\mathcal{D}[x : A](1, B) \cong \mathcal{D}(A, B)$ with identical chosen structure) and whose unit $\eta_{\mathcal{T}} : \mathcal{T} \xrightarrow{\sim} L(C(\mathcal{T}))$ is an isomorphism in $\mathbf{Typed}\lambda$ (a bijection on types and on provable-equality classes of typed terms in every context). Consequently, $C$ and $L$ induce an equivalence of categories $\mathbf{Typed}\lambda \simeq \mathbf{CCC}$. (If instead morphisms of $\mathbf{Typed}\lambda$ are unquotiented maps on raw syntax, $C \dashv L$ is a reflection with invertible counit $\varepsilon_{\mathcal{D}}$ and fully faithful right adjoint $L$.)

## Depends on

- [Category](../../../../CategoryTheory/categories-and-functors/category.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)
- [Adjunction between functors](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

None.

## Expansion

Add planned definition pages for chosen-structure Cartesian closed categories with strict CCC functors and for general simply typed $\lambda$-theories with $\beta\eta$-congruence (terms/translations modulo provable equality). Prove: (1) $C(\mathcal{T})$ satisfies the universal properties of terminal object, products, and exponentials via surjective pairing and $\beta\eta$-rules; (2) Lambek's functional completeness theorem for polynomial Cartesian closed categories $\mathcal{D}[x]$ (every polynomial arrow $1 \to B$ in $\mathcal{D}[x : A]$ corresponds uniquely to a morphism $A \to B$ in $\mathcal{D}$); (3) functoriality and the adjunction $C \dashv L$ ([adjunctions](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)), showing that the counit $\varepsilon_{\mathcal{D}} : C(L(\mathcal{D})) \cong \mathcal{D}$ is a strict isomorphism of chosen-structure CCCs and the unit $\eta_{\mathcal{T}} : \mathcal{T} \to L(C(\mathcal{T}))$ is an isomorphism modulo provable equality, establishing the equivalence $\mathbf{Typed}\lambda \simeq \mathbf{CCC}$ ([equivalence of categories](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)).

## Sources

- J. Lambek, "From $\lambda$-calculus to Cartesian closed categories", in *To H. B. Curry: Essays on Combinatory Logic, Lambda Calculus and Formalism*, Academic Press, 1980, 375–402.
- J. Lambek and P. J. Scott, *Introduction to Higher Order Categorical Logic*, Cambridge University Press, 1986, Part I, Sections 10–11, Theorem 11.3.

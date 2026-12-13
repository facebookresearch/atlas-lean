# Lambek's theorem: equivalence of simply typed λ-calculi and Cartesian closed categories

Simply typed $\lambda$-calculi with unit, binary products, and function types correspond functorially to small Cartesian closed categories: every typed $\lambda$-calculus generates a syntactic Cartesian closed category, and every small Cartesian closed category gives rise to its internal typed $\lambda$-calculus.

**Theorem (Lambek, 1980; Lambek and Scott, 1986, Part I, §§10–11).** Let $\mathbf{CCC}$ denote the category whose objects are small Cartesian closed categories equipped with chosen terminal object $1$, chosen binary products $(A \times B, \pi_1, \pi_2, \langle -, - \rangle)$, and chosen exponentials $(B^A, \mathrm{ev}, \mathrm{curry})$, and whose morphisms are strict Cartesian closed functors preserving the chosen structure on the nose. Let $\mathbf{Typed}\lambda$ denote the category whose objects are typed $\lambda$-calculi $\mathcal{T}$ (comprising a collection of types closed under $1$, $\times$, and $\to$—not restricted to freely generated types—together with typed terms, constants, and a congruence relation containing the $\beta\eta$-equations for $1$, $\times$, and $\to$) and whose morphisms are translations preserving the type constructors, term constructors, and derivable equations on the nose.

There exist functors:

- $C : \mathbf{Typed}\lambda \to \mathbf{CCC}$ (constructing the syntactic Cartesian closed category $C(\mathcal{T})$ whose objects are types of $\mathcal{T}$ and whose morphisms $A \to B$ are equivalence classes of terms $x : A \vdash t : B$ modulo derivable equality), and
- $L : \mathbf{CCC} \to \mathbf{Typed}\lambda$ (constructing the internal typed $\lambda$-calculus $L(\mathcal{D})$ whose types are the objects of $\mathcal{D}$, with $1$, $\times$, and $\to$ given by the chosen terminal, product, and exponential operations, and whose terms of type $A$ are morphisms $1 \to A$ in the polynomial category $\mathcal{D}[\bar{x}]$),

such that $C$ is left adjoint to $L$ ($C \dashv L$), the unit $\eta_{\mathcal{T}} : \mathcal{T} \to L(C(\mathcal{T}))$ is an isomorphism in $\mathbf{Typed}\lambda$ for every $\mathcal{T}$, and the counit $\varepsilon_{\mathcal{D}} : C(L(\mathcal{D})) \to \mathcal{D}$ is a full, faithful, and essentially surjective strict Cartesian closed functor (an equivalence of categories in the sense of `equivalence-of-categories.md`) for every $\mathcal{D} \in \mathbf{CCC}$. In particular, modulo natural isomorphism of Cartesian closed functors (or passing to equivalence of the underlying CCCs), $C$ and $L$ yield an equivalence between simply typed $\lambda$-calculi and small Cartesian closed categories.

## Depends on

- [Category](../../../CategoryTheory/categories-and-functors/category.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

None.

## Expansion

Add planned definition pages for small Cartesian closed categories with chosen structure and strict CCC-functors, polynomial categories $\mathcal{D}[x]$ (Lambek–Scott, Part I, §5), and typed $\lambda$-calculi with $1, \times, \to$ and $\beta\eta$-equality (noting that `StlcExtended` on `main` is a single fixed calculus with sums and no equations, so it does not cover general typed $\lambda$-theories). Prove: (1) $C(\mathcal{T})$ is a Cartesian closed category with chosen $1, \times, \to$ via the $\beta\eta$-laws (Part I, §10); (2) the internal language $L(\mathcal{D})$ built via the polynomial category $\mathcal{D}[\bar{x}]$ and functional completeness (Part I, §6 and §11) is a typed $\lambda$-calculus; and (3) establish the adjunction $C \dashv L$ whose unit $\mathcal{T} \xrightarrow{\sim} L(C(\mathcal{T}))$ is a strict isomorphism and whose counit $C(L(\mathcal{D})) \to \mathcal{D}$ is full, faithful, and essentially surjective (Part I, §11).

## Sources

- J. Lambek, "From λ-calculus to Cartesian closed categories", in *To H. B. Curry: Essays on Combinatory Logic, Lambda Calculus and Formalism* (J. P. Seldin and J. R. Hindley, eds.), Academic Press, 1980, 375–402.
- J. Lambek and P. J. Scott, *Introduction to Higher Order Categorical Logic*, Cambridge Studies in Advanced Mathematics 7, Cambridge University Press, 1986, Part I, §§5–6 and §§10–11.

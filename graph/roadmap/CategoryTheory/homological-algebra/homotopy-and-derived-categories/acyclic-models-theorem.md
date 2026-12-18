# Acyclic models theorem: for functors $F, G$ from a category with models to nonnegatively graded chain complexes of abelian groups, with $F$ free and $G$ acyclic on the models, every natural transformation on $H_0$ extends to a natural chain map $F \to G$, unique up to natural chain homotopy

Let $\mathcal{C}$ be a category and $\mathcal{M}$ a collection of objects of $\mathcal{C}$, the *models*. Let $F$ and $G$ be functors from $\mathcal{C}$ to chain complexes of abelian groups $(C_n)_{n \ge 0}$ and chain maps. Assume:

1. $F$ is *free with basis in $\mathcal{M}$*: for each $n \ge 0$ there are models $M_\alpha \in \mathcal{M}$ and elements $e_\alpha \in F_n(M_\alpha)$ such that, for every object $X$, the group $F_n(X)$ is free abelian with basis the elements $F(f)(e_\alpha)$, where $\alpha$ ranges over the indices and $f$ over the morphisms $M_\alpha \to X$.
2. $G$ is *acyclic on $\mathcal{M}$*: $H_n(G(M)) = 0$ for every $M \in \mathcal{M}$ and every $n \ge 1$.

Then for every natural transformation $\Phi\colon H_0(F) \to H_0(G)$ there is a natural transformation $\tau\colon F \to G$ whose components are chain maps $\tau_X\colon F(X) \to G(X)$ with $H_0(\tau_X) = \Phi_X$ for all $X$. Any two such $\tau, \tau'$ are naturally chain homotopic: there are chain homotopies $D_X$ between $\tau_X$ and $\tau'_X$ with $D_Y \circ F(f) = G(f) \circ D_X$ for every morphism $f\colon X \to Y$.

## Proof sketch

Build $\tau_n$ by induction on $n$. Define it on the basis elements $e_\alpha \in F_n(M_\alpha)$ and extend by $\tau(F(f)e_\alpha) = G(f)\tau(e_\alpha)$; the universal property of free abelian groups makes this a natural homomorphism. By the axiom of choice, choose $\tau_0(e_\alpha)$ representing $\Phi[e_\alpha]$. For $n \ge 1$, choose $\tau_n(e_\alpha)$ with boundary $\tau_{n-1}\partial e_\alpha$. That element is a boundary: for $n = 1$ it represents $\Phi[\partial e_\alpha] = 0$, and for $n \ge 2$ it is a cycle of positive degree, so acyclicity applies. For uniqueness, $\tau - \tau'$ is zero on $H_0$, and the same induction, again choosing by the axiom of choice, builds a natural chain homotopy $D$.

## Expansion

A good expansion of this node links each result it uses: Chain complex of modules over a ring $R$ (of abelian groups when $R = \mathbb{Z}$); Chain homotopy between chain maps $f, g\colon A \to B$ of chain complexes of $R$-modules; Chain map between chain complexes of $R$-modules; A chain map $f$ between chain complexes of $R$-modules induces well-defined $R$-module homomorphisms $f_*[a] = [f(a)]$ on homology, functorially; Free abelian group on a set: the abelian group of finite formal integer linear combinations of its elements, which form a basis; Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries; Axiom of choice; Universal property of free modules: every function from a basis of a free R-module F into an R-module M extends uniquely to an R-module homomorphism F → M.

## Depends on

- [Category](../../categories-and-functors/category.md)
- [Functor](../../categories-and-functors/functor.md)
- [Natural transformation](../../categories-and-functors/natural-transformations-and-natural-isomorphisms/natural-transformation.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.

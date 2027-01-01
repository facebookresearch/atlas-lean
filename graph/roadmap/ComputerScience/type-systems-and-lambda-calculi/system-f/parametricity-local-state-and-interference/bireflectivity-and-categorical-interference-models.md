# Bireflectivity and categorical interference models

Categorical models of interference control and object-based local state use *bireflective subcategories*—to model passive (shareable, read-only) types inside a symmetric monoidal closed category—and *object-based / Yoneda-embedded event-history models* that represent stateful objects directly by their observable action sequences rather than global stores.

In an affine symmetric monoidal closed category $\mathcal{C}$ modeling Syntactic Control of Interference, the full subcategory of *passive* types, with inclusion $J : \mathcal{P} \hookrightarrow \mathcal{C}$, is *bireflective* when $J$ admits a left adjoint $P : \mathcal{C} \to \mathcal{P}$ that is simultaneously its right adjoint (reflector and coreflector coincide). The endofunctor $J P$ of $\mathcal{C}$ is then both an idempotent monad and an idempotent comonad. The model also requires that the monoidal structure is cartesian on $\mathcal{P}$, so that passive objects carry canonical diagonals (contraction) while active objects need not. The adjunctions do not imply this: for $\mathcal{P} = \mathcal{C}$ the identity is both adjoints, and an affine category need not have diagonals.

Complementarily, in *object-based semantics*, stateful storage cells and objects are modeled via coherent spaces of finite state-transition traces (acceptors) embedded via a Yoneda-style functor into presheaves over action histories: state stays strictly local to each object, irreversibility of state mutation is built into trace coherence, and interference corresponds directly to sharing of object instances.

## Depends on

- [Syntactic Control of Interference](syntactic-control-of-interference.md)
- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)

## Proof depends on

None.

## Sources

- U. S. Reddy, "Global State Considered Unnecessary: An Introduction to Object-Based Semantics", *Lisp and Symbolic Computation* 9(1), 1996, pp. 7–76, [DOI 10.1007/BF01806032](https://doi.org/10.1007/BF01806032), Sections 2–5.
- F. J. Oles, *A Category-Theoretic Approach to the Semantics of Programming Languages*, PhD thesis, Syracuse University, 1982, [Surface Archive](https://surface.syr.edu/eecs_techreports/), Chapter 4.

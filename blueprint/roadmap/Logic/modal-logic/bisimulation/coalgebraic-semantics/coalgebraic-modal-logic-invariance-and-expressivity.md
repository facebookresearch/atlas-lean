# Invariance and expressivity of coalgebraic modal logic

Modal formulas interpreted through predicate liftings cannot distinguish behaviourally equivalent states, and for finitary functors a suitable choice of liftings distinguishes all others.

Let $T$ be a functor on sets and let each modal operator be interpreted by a [predicate lifting](predicate-liftings-and-coalgebraic-modal-logic.md).

**Theorem.**

1. *(Invariance.)* Let $f \colon (C, \gamma) \to (D, \delta)$ be a coalgebra morphism and let the valuations satisfy $V_C(p) = f^{-1}[V_D(p)]$ for every propositional variable $p$. Then for every formula $\varphi$ and state $c \in C$, $c \models \varphi$ if and only if $f(c) \models \varphi$. Hence [behaviourally equivalent](coalgebra-of-a-set-endofunctor.md) states satisfy the same formulas without propositional variables.
2. *(Expressivity.)* Let $T$ be finitary, that is, preserve directed colimits. Then there is a set of predicate liftings, each of finite arity, whose modal logic with finite conjunctions characterizes behavioural equivalence: two states satisfying the same formulas are behaviourally equivalent. Unary liftings do not always suffice: the double finite powerset functor $\mathcal{P}_{\mathrm{fin}}\mathcal{P}_{\mathrm{fin}}$ admits no separating set of unary predicate liftings.

Invariance is an induction on formulas whose modal step is exactly naturality: for a morphism, $\gamma^{-1} \circ (Tf)^{-1} = f^{-1} \circ \delta^{-1}$, and naturality gives $(Tf)^{-1} \circ [\![L]\!]_D = [\![L]\!]_C \circ f^{-1}$.

The finitary hypothesis matters. On Kripke frames, coalgebras of the full powerset functor, the basic modal language with finite conjunctions characterizes bisimilarity on image-finite frames but not on all frames; for arbitrary frames one needs infinitary conjunctions. The finite powerset functor is finitary, and for it the box lifting already gives an expressive logic: this is the one-relation case of the [Hennessy–Milner theorem](../../../../ComputerScience/concurrency-and-distributed-systems/behavioral-equivalence-and-transition-systems/hennessy-milner-logic/hennessy-milner-theorem.md) for image-finite systems.

## Depends on

- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Expansion

Item 1 is short and could be split into a lemma about one morphism and a corollary about behavioural equivalence. Item 2 needs the definition of finitary (ω-accessible) functors on sets and of separating sets of polyadic predicate liftings, and splits into the existence of a separating set of finitary-arity liftings for every finitary functor and the expressivity of the finitary logic of any separating set.

## Sources

- A. Kurz, "Coalgebras and their logics", *ACM SIGACT News* 37(2), 2006, 57–77 (Logic Column), [doi:10.1145/1140612.1140628](https://doi.org/10.1145/1140612.1140628), open copy [arXiv:cs/0605128v1](https://arxiv.org/abs/cs/0605128v1): Section 1.2 (invariance under bisimilarity as a routine induction using naturality, diagram (9); modal logic characterizes bisimilarity under infinitary conjunctions or on finitely branching systems) and Section 1.5, paragraph "Coalgebras and Modal Logic" (for any finitary functor on sets there is a modal logic given by predicate liftings that characterizes bisimilarity, due to Schröder and to Klin).
- L. Schröder and D. Pattinson, "Strong completeness of coalgebraic modal logics", STACS 2009, LIPIcs 3, 673–684, [doi:10.4230/LIPIcs.STACS.2009.1855](https://doi.org/10.4230/LIPIcs.STACS.2009.1855): Section 1, Definitions 1.6 and 1.8 (the semantics and the separating property used in expressivity results).
- M. Hennessy and R. Milner, "Algebraic laws for nondeterminism and concurrency", *Journal of the ACM* 32(1), 1985, 137–161, [doi:10.1145/2455.2460](https://doi.org/10.1145/2455.2460): Section 2.2, Theorem 2.2 (for image-finite systems, observational equivalence coincides with equality of Hennessy–Milner theories).
- L. Schröder, "Expressivity of coalgebraic modal logic: the limits and beyond", in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, LNCS 3441, Springer, 2005, 440–454, [doi:10.1007/978-3-540-31982-5_28](https://doi.org/10.1007/978-3-540-31982-5_28): Definition 4 (κ-accessible functors), Definition 12 (expressive languages), Example 19.4 (the double finite powerset functor has no separating set of unary predicate liftings), Definitions 33–34 (polyadic predicate liftings and their logic), Theorem 35 (for κ-accessible $T$ and a separating set of polyadic liftings, the logic with conjunctions of size less than κ is expressive) and Corollary 38 (every κ-accessible functor has a separating set of polyadic liftings of arity less than κ).

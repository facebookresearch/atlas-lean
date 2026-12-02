# Invariance and expressivity of coalgebraic modal logic

Modal formulas interpreted through predicate liftings cannot distinguish behaviourally equivalent states, and for finitary functors a suitable choice of liftings distinguishes all others.

Let $T$ be a functor on sets and let each modal operator be interpreted by a [predicate lifting](predicate-liftings-and-coalgebraic-modal-logic.md).

**Theorem.**

1. *(Invariance.)* Let $f \colon (C, \gamma) \to (D, \delta)$ be a coalgebra morphism and let the valuations satisfy $V_C(p) = f^{-1}[V_D(p)]$ for every propositional variable $p$. Then for every formula $\varphi$ and state $c \in C$, $c \models \varphi$ if and only if $f(c) \models \varphi$. Hence [behaviourally equivalent](coalgebra-of-a-set-endofunctor.md) states satisfy the same formulas without propositional variables.
2. *(Expressivity.)* For every finitary functor $T$ on sets there is a set of predicate liftings whose modal logic characterizes behavioural equivalence: two states satisfying the same formulas are behaviourally equivalent.

Invariance is an induction on formulas whose modal step is exactly naturality: for a morphism, $\gamma^{-1} \circ (Tf)^{-1} = f^{-1} \circ \delta^{-1}$, and naturality gives $(Tf)^{-1} \circ [\![L]\!]_D = [\![L]\!]_C \circ f^{-1}$.

The finitary hypothesis matters. On Kripke frames, coalgebras of the full powerset functor, the basic modal language with finite conjunctions characterizes bisimilarity only on image-finite frames; for arbitrary frames one needs infinitary conjunctions. The finite powerset functor is finitary, and for it the box lifting already gives an expressive logic, the Hennessy–Milner theorem.

## Depends on

- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Expansion

Item 1 is short and could be split into a lemma about one morphism and a corollary about behavioural equivalence. Item 2 needs the definition of finitary functors on sets and the primary expressivity theorem of Schröder (separating sets of liftings for finitary functors), whose refereed journal version could not be opened for this page; the survey settles the existence statement as given. The image-finite Hennessy–Milner theorem for Kripke frames is a separate page.

## Sources

- A. Kurz, "Coalgebras and their logics", *ACM SIGACT News* 37(2), 2006, 57–77 (Logic Column), [doi:10.1145/1140612.1140628](https://doi.org/10.1145/1140612.1140628), open copy [arXiv:cs/0605128v1](https://arxiv.org/abs/cs/0605128v1): Section 1.2 (invariance under bisimilarity as a routine induction using naturality, diagram (9); modal logic characterizes bisimilarity under infinitary conjunctions or on finitely branching systems) and Section 1.5, paragraph "Coalgebras and Modal Logic" (for any finitary functor on sets there is a modal logic given by predicate liftings that characterizes bisimilarity, due to Schröder and to Klin).
- L. Schröder and D. Pattinson, "Strong completeness of coalgebraic modal logics", STACS 2009, LIPIcs 3, 673–684, [doi:10.4230/LIPIcs.STACS.2009.1855](https://doi.org/10.4230/LIPIcs.STACS.2009.1855): Section 1, Definitions 1.6 and 1.8 (the semantics and the separating property used in expressivity results).

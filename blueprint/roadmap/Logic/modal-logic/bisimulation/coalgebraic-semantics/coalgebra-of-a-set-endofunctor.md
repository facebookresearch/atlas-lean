# Coalgebra of a set endofunctor and behavioural equivalence

Coalgebras give one notion of state-based system, parametrized by a functor that describes what a single transition step produces; Kripke frames, labelled transition systems, automata and probabilistic systems are all instances, and each comes with the same canonical notion of behavioural equivalence.

Let $T \colon \mathbf{Set} \to \mathbf{Set}$ be a functor, mapping sets $X$ to sets $TX$ and functions $f \colon X \to Y$ to functions $Tf \colon TX \to TY$, preserving identities and composition. A *$T$-coalgebra* is a pair $(C, \gamma)$ of a set $C$ of states and a function $\gamma \colon C \to TC$, the transition structure. A *morphism* $f \colon (X, \xi) \to (Y, \nu)$ of $T$-coalgebras is a function $f \colon X \to Y$ with $Tf \circ \xi = \nu \circ f$. Two states $x$ and $y$, of possibly different coalgebras, are *behaviourally equivalent* if there are coalgebra morphisms $f$ and $g$ into a common coalgebra with $f(x) = g(y)$; equivalently, behavioural equivalence is the smallest equivalence relation containing every pair $x \simeq f(x)$ with $f$ a coalgebra morphism.

Examples, for a set $L$ of letters and a set $A$ of actions:

- For the covariant powerset functor $\mathcal{P}$, with $\mathcal{P}f$ taking direct images, coalgebras are Kripke frames, a set of worlds, possibly empty, with an accessibility relation, as in a [Kripke model](../../kripke-semantics/kripke-model.md) but without a valuation: a relation $R \subseteq W \times W$ is the same as a map $W \to \mathcal{P}W$. A function between frames is a coalgebra morphism exactly when its graph satisfies the forth and back conditions of a [bisimulation](../bisimulation.md).
- For $BX = \mathcal{P}(A \times X)$, coalgebras are labelled transition systems with labels in $A$, and for $BX = (\mathcal{P}_{\mathrm{fin}} X)^A$ they are the image-finite ones. For $BX = \mathcal{P}(A \times X)$, a state $x$ of a labelled transition system $(X, \xi)$ and a state $y$ of a labelled transition system $(Y, \nu)$ are strongly bisimilar exactly when there are a coalgebra $(R, \rho)$, coalgebra morphisms $p \colon (R, \rho) \to (X, \xi)$ and $q \colon (R, \rho) \to (Y, \nu)$, and an element $r \in R$ with $p(r) = x$ and $q(r) = y$. The existence of such a span alone says nothing about $x$ and $y$: the empty coalgebra gives a span between any two systems.
- For $TX = 2 \times X^L$, coalgebras are deterministic automata over the input alphabet $L$ with a set of accepting states, and two states are behaviourally equivalent exactly when they accept the same language.
- For the functor $\mathcal{D}$ of finitely supported probability distributions, coalgebras are probabilistic transition systems.

A $T$-coalgebra $(P, \pi)$ is *final* if from every $T$-coalgebra there is exactly one coalgebra morphism into $(P, \pi)$. Final coalgebras need not exist. When one exists, two states of two coalgebras are behaviourally equivalent exactly when the unique morphisms into the final coalgebra identify them, so the final coalgebra holds one representative of each behaviour; by [Lambek's lemma](lambek-lemma-for-final-coalgebras.md) its transition structure $\pi \colon P \to TP$ is a bijection. For example, for $TX = L \times X$ the final coalgebra is the set of infinite streams over $L$; for $TX = 2 \times X^L$ it is the set of all languages over $L$, with language derivatives as transitions; and for $BX = (\mathcal{P}_{\mathrm{fin}} X)^A$ it is the set of rooted image-finite trees with branches labelled in $A$, taken up to bisimulation.

The functor is the only parameter, so constructions and theorems proved for all functors, or all functors with a stated property, apply to every kind of system at once.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Bisimulation](../bisimulation.md)

## Proof depends on

None.

## Expansion

The example claims are results and should become pages of their own: morphisms of powerset coalgebras are functional bisimulations; for labelled transition systems, strong bisimilarity of two states is witnessed by an element of the carrier of a span of coalgebra morphisms; behavioural equivalence for deterministic automata is language equality; behavioural equivalence is identification in the final coalgebra; and each of the three final coalgebras above is final. A page for labelled transition systems as a definition would serve the second example.

## Sources

- L. Schröder and D. Pattinson, "Strong completeness of coalgebraic modal logics", STACS 2009, LIPIcs 3, 673–684, [doi:10.4230/LIPIcs.STACS.2009.1855](https://doi.org/10.4230/LIPIcs.STACS.2009.1855): Section 1, Definition 1.4 (coalgebras for an endofunctor on sets) and Examples 1.5 (powerset coalgebras as Kripke frames, multigraphs, probabilistic systems).
- A. Kurz, "Coalgebras and their logics", *ACM SIGACT News* 37(2), 2006, 57–77 (Logic Column), [doi:10.1145/1140612.1140628](https://doi.org/10.1145/1140612.1140628), open copy [arXiv:cs/0605128v1](https://arxiv.org/abs/cs/0605128v1): Section 1.1, Table 1 and paragraph "Bisimilarity" (morphisms of coalgebras, behavioural equivalence with its two equivalent formulations in footnote 2, morphisms of powerset coalgebras as bisimulations, deterministic automata and language equivalence) and paragraph "Final Coalgebras" (definition, behavioural equivalence as identification in the final coalgebra, the final coalgebras of streams and of languages with derivatives).
- J. J. M. M. Rutten, "Universal coalgebra: a theory of systems", *Theoretical Computer Science* 249(1), 2000, 3–80, [doi:10.1016/S0304-3975(00)00056-6](https://doi.org/10.1016/S0304-3975%2800%2900056-6); read in the report version CWI CS-R9652 ([open copy](https://ir.cwi.nl/pub/4802)), whose numbering is cited here: Section 2, Example 2.1 (labelled transition systems as $\mathcal{P}(A \times X)$-systems), the definition of bisimulation between systems and of bisimilar states, and Example 2.1 continued (for $\mathcal{P}(A \times X)$ these bisimulations are exactly the bisimulations of concurrency theory); Section 5, Lemma 5.3 (the image of a pair of homomorphisms with a common domain is a bisimulation); Section 9, Theorem 9.1.
- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291, [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), open copy [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/215), [PDF](https://era.ed.ac.uk/bitstreams/43947d9f-ee38-46c0-b2e8-aec1c8229168/download): Section 4 (coalgebras of $BX = (\mathcal{P}_{\mathrm{fin}}X)^A$ as image-finite transition systems; final coalgebras need not exist, and for this $B$ the final coalgebra is the set of rooted image-finite trees labelled in $A$ up to bisimulation).

# Coalgebra of a set endofunctor and behavioural equivalence

Coalgebras give one notion of state-based system, parametrized by a functor that describes what a single transition step produces; Kripke frames, labelled transition systems, automata and probabilistic systems are all instances, and each comes with the same canonical notion of behavioural equivalence.

Let $T \colon \mathbf{Set} \to \mathbf{Set}$ be a functor, mapping sets $X$ to sets $TX$ and functions $f \colon X \to Y$ to functions $Tf \colon TX \to TY$, preserving identities and composition. A *$T$-coalgebra* is a pair $(C, \gamma)$ of a set $C$ of states and a function $\gamma \colon C \to TC$, the transition structure. A *morphism* $f \colon (X, \xi) \to (Y, \nu)$ of $T$-coalgebras is a function $f \colon X \to Y$ with $Tf \circ \xi = \nu \circ f$. Two states $x$ and $y$, of possibly different coalgebras, are *behaviourally equivalent* if there are coalgebra morphisms $f$ and $g$ into a common coalgebra with $f(x) = g(y)$; equivalently, behavioural equivalence is the smallest equivalence relation containing every pair $x \simeq f(x)$ with $f$ a coalgebra morphism.

Examples, for a set $C$ of labels:

- For the covariant powerset functor $\mathcal{P}$, with $\mathcal{P}f$ taking direct images, coalgebras are [Kripke frames](../../kripke-semantics/kripke-model.md): a relation $R \subseteq W \times W$ is the same as a map $W \to \mathcal{P}W$. A function between frames is a coalgebra morphism exactly when its graph is a [bisimulation](../bisimulation.md).
- For $BX = (\mathcal{P}_{\mathrm{fin}} X)^A$, coalgebras are image-finite labelled transition systems with labels in $A$, and two such systems are strongly bisimilar exactly when there is a span of coalgebra morphisms between them.
- For $TX = 2 \times X^C$, coalgebras are deterministic automata over the input alphabet $C$ with a set of accepting states, and two states are behaviourally equivalent exactly when they accept the same language.
- For the functor $\mathcal{D}$ of finitely supported probability distributions, coalgebras are probabilistic transition systems.

The functor is the only parameter, so constructions and theorems proved for all functors, or all functors with a stated property, apply to every kind of system at once.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Bisimulation](../bisimulation.md)

## Proof depends on

None.

## Expansion

The example claims (morphisms of powerset coalgebras are functional bisimulations; behavioural equivalence for deterministic automata is language equality; bisimilarity of image-finite systems as spans) are results and should become pages of their own. A page for labelled transition systems as a definition would serve the second example.

## Sources

- L. Schröder and D. Pattinson, "Strong completeness of coalgebraic modal logics", STACS 2009, LIPIcs 3, 673–684, [doi:10.4230/LIPIcs.STACS.2009.1855](https://doi.org/10.4230/LIPIcs.STACS.2009.1855): Section 1, Definition 1.4 (coalgebras for an endofunctor on sets) and Examples 1.5 (powerset coalgebras as Kripke frames, multigraphs, probabilistic systems).
- A. Kurz, "Coalgebras and their logics", *ACM SIGACT News* 37(2), 2006, 57–77 (Logic Column), [doi:10.1145/1140612.1140628](https://doi.org/10.1145/1140612.1140628), open copy [arXiv:cs/0605128v1](https://arxiv.org/abs/cs/0605128v1): Section 1.1, Table 1 and paragraph "Bisimilarity" (morphisms of coalgebras, behavioural equivalence with its two equivalent formulations in footnote 2, morphisms of powerset coalgebras as bisimulations, deterministic automata and language equivalence).
- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291, [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), open copy [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/215): Section 4 (coalgebras of $BX = (\mathcal{P}_{\mathrm{fin}}X)^A$ as image-finite transition systems; bisimilarity as existence of a span of coalgebra homomorphisms).

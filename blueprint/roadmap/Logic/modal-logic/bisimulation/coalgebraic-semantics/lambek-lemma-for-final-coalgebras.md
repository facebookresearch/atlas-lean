# Lambek's lemma for final coalgebras

A final coalgebra contains exactly one representative of every possible behaviour, and its transition structure is a bijection.

A $T$-coalgebra $(P, \pi)$ is *final* if from every $T$-coalgebra $(C, \gamma)$ there is exactly one [coalgebra morphism](coalgebra-of-a-set-endofunctor.md) into $(P, \pi)$.

**Theorem (Lambek).** If $(P, \pi)$ is a final $T$-coalgebra, then $\pi \colon P \to TP$ is an isomorphism.

The proof applies finality to the coalgebra $(TP, T\pi)$: the unique morphism $h \colon TP \to P$ composed with $\pi$ is an endomorphism of the final coalgebra, hence the identity, and $\pi \circ h$ is then the identity of $TP$ as well.

When a final coalgebra exists, two states of two coalgebras are behaviourally equivalent exactly when the unique morphisms into the final coalgebra identify them, so the final coalgebra provides a canonical representative for each behaviour. For streams over $C$, given by $TX = C \times X$, the final coalgebra is the set of infinite streams; for deterministic automata, $TX = 2 \times X^C$, it is the set of all languages over $C$ with language derivatives as transitions; for $BX = (\mathcal{P}_{\mathrm{fin}}X)^A$ it is the set of rooted image-finite trees with branches labelled in $A$, taken up to bisimulation.

Final coalgebras need not exist, and by the lemma a final coalgebra, when it exists, is a fixed point $P \cong TP$ of the functor.

## Depends on

- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Expansion

The characterization of behavioural equivalence through the final coalgebra and each of the three concrete final coalgebras are separate results for separate pages; the existence theorem for final coalgebras (for bounded or accessible functors) is not covered here.

## Sources

- J. J. M. M. Rutten, "Universal coalgebra: a theory of systems", *Theoretical Computer Science* 249(1), 2000, 3–80, [doi:10.1016/S0304-3975(00)00056-6](https://doi.org/10.1016/S0304-3975%2800%2900056-6); read in the report version CWI CS-R9652 ([open copy](https://ir.cwi.nl/pub/4802)), whose numbering is cited here: Section 9, Theorem 9.1 (the transition structure of a final system is an isomorphism, credited to Lambek) and its proof.
- A. Kurz, "Coalgebras and their logics", *ACM SIGACT News* 37(2), 2006, 57–77 (Logic Column), [doi:10.1145/1140612.1140628](https://doi.org/10.1145/1140612.1140628), open copy [arXiv:cs/0605128v1](https://arxiv.org/abs/cs/0605128v1): Section 1.1, paragraph "Final Coalgebras" (definition, behavioural equivalence as identification in the final coalgebra, and the stream, language and powerset examples).
- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291, [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), open copy [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/215): Section 4 (final coalgebras need not exist; for $BX = (\mathcal{P}_{\mathrm{fin}}X)^A$ the final coalgebra exists and is the set of image-finite labelled trees up to bisimulation).

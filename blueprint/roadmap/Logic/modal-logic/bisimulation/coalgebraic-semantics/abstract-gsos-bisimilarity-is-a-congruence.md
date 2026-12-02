# Abstract GSOS: universal semantics and bisimilarity as a congruence

Operational rules in abstract GSOS form automatically yield a compositional semantics, and when the behaviour functor preserves weak pullbacks this semantics identifies exactly the bisimilar programs; for concrete GSOS this is the theorem that strong bisimilarity is a congruence.

Let $\Sigma$ and $B$ be endofunctors on sets, with $\Sigma$ freely generating the term monad $T$ and $B$ cofreely generating a comonad $D$, and let $\rho \colon \Sigma(\mathrm{Id} \times B) \Rightarrow BT$ be an [abstract GSOS rule](gsos-rules-as-natural-transformations.md). A *$\rho$-model* is a set $X$ with a $\Sigma$-algebra structure $h \colon \Sigma X \to X$ and a $B$-coalgebra structure $k \colon X \to BX$ such that $k \circ h = B(h^*) \circ \rho_X \circ \Sigma\langle \mathrm{id}, k \rangle$, where $h^* \colon TX \to X$ extends $h$; these are the bialgebras of the distributive law of $T$ over $D$ induced by $\rho$.

**Theorem (Turi and Plotkin).**

1. There is an initial $\rho$-model, carried by the closed terms $T\emptyset$ with the operational semantics given by the rules, and a final $\rho$-model, carried by the final $B$-coalgebra; the unique morphism from the first to the second is at once the initial-algebra semantics and the final-coalgebra semantics of the programs.
2. Two programs with the same universal semantics are $B$-bisimilar. If $B$ preserves weak pullbacks, the converse also holds, so the universal semantics is fully abstract for $B$-bisimulation, and every $\rho$-model has a final bicongruence.

For the behaviour functor $BX = (\mathcal{P}_{\mathrm{fin}}X)^A$ of image-finite labelled transition systems with finite $A$, which preserves weak pullbacks, this specializes to the theorem of Bloom, Istrail and Meyer: for an image-finite set of GSOS rules, strong bisimilarity on closed terms is a congruence for all operators of the signature. The same conclusions hold for the dual format of tree rules, which allow lookahead on transitions of arguments.

## Depends on

- [GSOS rules are natural transformations](gsos-rules-as-natural-transformations.md)
- [Lambek's lemma for final coalgebras](lambek-lemma-for-final-coalgebras.md)

## Proof depends on

- [GSOS rules are natural transformations](gsos-rules-as-natural-transformations.md)
- [Lambek's lemma for final coalgebras](lambek-lemma-for-final-coalgebras.md)

## Expansion

Needs pages for distributive laws of a monad over a comonad, for bialgebras and $\rho$-models, and for weak pullback preservation. The proof splits into the lifting correspondence (Theorem 7.1), the adjunctions of Theorems 7.2–7.3 giving initial and final bialgebras, and the full abstraction corollaries. The concrete congruence theorem for GSOS is a separate page; its primary journal source could not be opened and the categorical derivation is the one cited.

## Sources

- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291, [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), open copy [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/215): Section 5 (operational monads and structural recursion), Section 7.1 (distributive laws, Theorem 7.1), Section 7.2 (bialgebras and $\rho$-models, equation (15)), Section 7.3, Corollaries 7.1–7.5 (initial and final $\rho$-models, universal semantics, full abstraction and final bicongruence under weak pullback preservation, specialized to the congruence property of bisimulation for GSOS and tree rules).
- B. Klin and B. Nachyła, "Distributive laws and decidable properties of SOS specifications", EXPRESS/SOS 2014, *EPTCS* 160, 79–93, [doi:10.4204/EPTCS.160.8](https://doi.org/10.4204/EPTCS.160.8): Section 1 (specifications giving rise to distributive laws induce a coalgebra on closed terms for which bisimilarity is a congruence, and an interpretation of the signature on the final coalgebra).

# Cell spectra are filtered unions of finite subcomplexes

Fix an $I$-cell presentation of a simplicial symmetric spectrum $C$ in the stable model, where $I$ is the set of free simplex-boundary inclusions. Then $C$ is the ordinary filtered colimit of its finite sub-$I$-cell complexes in that presentation, with levelwise inclusions. For any ordinarily finitely presentable spectrum $A$, the canonical map
$\operatorname*{colim}_{C'\subseteq C}\operatorname{Hom}(A,C')\longrightarrow\operatorname{Hom}(A,C)$
is a bijection, where $C'$ runs over those finite subcomplexes. In particular a map factors at a finite stage, and equality of two representatives is detected at a common finite stage.

## Proof sketch

Apply the finite-sub-$I$-cell construction to the chosen presentation. The free boundaries are finitely presentable by the free–evaluation adjunction, and the free cell maps are levelwise monomorphisms. At every successor stage each new attaching map factors through a finite subcomplex of the preceding stage. Finite unions of the chosen supports and the finitely many new cells form finite subcomplexes: at each level the pushout along the free boundary adds its complement and does not identify distinct old elements. At a limit stage each finite collection of cells occurs before that stage. Thus finite subcomplexes form a filtered system whose levelwise union is $C$. Applying $\operatorname{Hom}(A,-)$ gives the claimed bijection by ordinary finite presentability.

## Depends on

- [Generating cells in the simplicial symmetric stable model](simplicial-symmetric-generating-cells.md)

## Proof depends on

- [Free finite simplicial spectra are finitely presentable](free-finite-simplicial-spectra-are-finitely-presentable.md)

## Expansion

Construct the finite-support diagram and prove its union property.

## Sources

- B. Toën and M. Vaquié, *Moduli of objects in dg-categories*, Ann. Sci. Éc. Norm. Supér. 40 (2007), 387–444, [published edition](https://doi.org/10.1016/j.ansens.2007.05.001), Proposition 2.2(3), proof, pp. 397–398, for a cell complex as the filtered colimit of its finite sub-$I$-cell complexes with finite attaching data.
- M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000), 149–208, [published edition](https://doi.org/10.1090/S0894-0347-99-00320-3), Propositions 2.2.6(3), 2.2.7(1)–(2), and 3.4.2(1), for the free–evaluation adjunction, levelwise injective free cells and the stable generating cofibrations.

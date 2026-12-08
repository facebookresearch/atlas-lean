# Frame consequence for ALC concepts

For a finite set $R$ of role names, let $\mathrm{ALC}^{R}$ consist of the ALC concepts whose role names lie in $R$. An $R$-frame $\mathcal F$ has a nonempty domain $\Delta^{\mathcal F}$ and a binary relation $r^{\mathcal F}$ for each $r\in R$. An ALC interpretation is based on $\mathcal F$ if it has exactly that domain and those role relations.

For a concept $C\in\mathrm{ALC}^{R}$, write $\mathcal F\models C$ if $C^{\mathcal I}=\Delta^{\mathcal F}$ in every interpretation $\mathcal I$ based on $\mathcal F$. In a pointed frame $(\mathcal F,d)$, where $d\in\Delta^{\mathcal F}$, write $(\mathcal F,d)\models C$ if $d\in C^{\mathcal I}$ in every such interpretation. For $C,D\in\mathrm{ALC}^{R}$, write $C\models_{\mathrm{fr}}D$ if for every $R$-frame $\mathcal F$, $\mathcal F\models C$ implies $\mathcal F\models D$. This compares frame validities, each of which independently quantifies over interpretations of concept names; it is not the implication $C^{\mathcal I}\subseteq D^{\mathcal I}$ in each interpretation.

## Depends on

- [Concept](../../../alc-description-logic/concept.md)
- [Interpretation](../../../alc-description-logic/interpretation.md)
- [A frame as a first-order structure](../../../standard-translation-of-modal-logic/frame-structure.md)
- [Global validity in a Kripke model](../../../kripke-semantics/valid.md)

## Proof depends on

None.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, p. 746 (frame, frame validity, semantic consequence and restriction to $R$), and Appendix C, p. 767 (pointed validity).

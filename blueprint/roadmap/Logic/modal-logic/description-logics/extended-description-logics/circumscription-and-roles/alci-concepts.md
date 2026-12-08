# ALCI concepts

ALCI extends ALC by allowing either a role name $r$ or its formal inverse $r^-$ in existential and universal restrictions. If $r$ denotes $r^{\mathcal I}$ in an interpretation $\mathcal I$, then

$$
(r^-)^{\mathcal I}=\{(d,e)\mid (e,d)\in r^{\mathcal I}\}.
$$

An interpretation $\mathcal I$ has a nonempty domain. Concepts use the ALC Boolean operations and the same role restrictions on these relations. A universal restriction $\forall R.C$ is $\neg\exists R.\neg C$. An inverse is not a second, independently interpreted role name.

## Expansion

Statement prerequisites:

- [Concept](../../../alc-description-logic/concept.md)
- [Interpretation](../../../alc-description-logic/interpretation.md)

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §2, Figure 1 (p. 720) and the paragraph on the fragments of ALCQIO (p. 721).

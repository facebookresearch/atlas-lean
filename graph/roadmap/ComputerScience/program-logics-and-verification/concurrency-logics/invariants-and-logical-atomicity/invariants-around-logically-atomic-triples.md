# Invariants around logically atomic triples

In Iris 1.0, an invariant can be opened around any expression with a logically atomic specification, not only around physically atomic ones: its content joins the atomic pre- and postcondition and its name joins the shared mask.

**Theorem (rule LAINV).** In the Iris 1.0 logic, if $\langle x.\ \triangleright R \ast \alpha \rangle\ e\ \langle v.\ \triangleright R \ast \beta \rangle^{\mathcal{E}_M}_{\mathcal{E}}$ and $\iota \notin \mathcal{E}_M$, then

$$
\boxed{R}^{\iota} \vdash \langle x.\ \alpha \rangle\ e\ \langle v.\ \beta \rangle^{\mathcal{E}_M}_{\mathcal{E} \uplus \{\iota\}},
$$

where $\boxed{R}^{\iota}$ is the Iris 1.0 invariant assertion and $\uplus$ requires $\iota \notin \mathcal{E}$.

## Depends on

- [Invariants and masks in Iris 1.0](iris-1-invariants-and-masks.md)
- [Logically atomic triples in Iris 1.0](iris-1-logically-atomic-triples.md)

## Proof depends on

- [Logically atomic triples in Iris 1.0](iris-1-logically-atomic-triples.md)

## Expansion

The POPL paper presents this rule among the derived rules of logically atomic triples without printing its derivation. An expansion should give the derivation in Iris 1.0, tracking the mask changes when the invariant is opened and closed.

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §7.1, p. 11, Figure 14 (rule LAINV).

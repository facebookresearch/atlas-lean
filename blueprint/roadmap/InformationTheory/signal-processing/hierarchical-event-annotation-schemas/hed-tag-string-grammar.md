# Formal context-free grammar for parenthesized HED tag strings

The surface syntax of HED event annotations is modeled by a factored context-free grammar generating top-level event lists of atomic tags and nested parenthesized tag groups, keeping the event root distinct from parenthesized groups.

**Definition.** Over the lexed terminal token alphabet $\Sigma_{\mathrm{tok}} = \{\mathtt{(},\, \mathtt{)},\, \mathtt{,},\, \mathsf{TAG}\}$ (where $\mathsf{TAG}$ ranges over nonempty slash-separated tag, value, or extension tokens containing no parentheses or commas), define the **HED tag-string grammar** $G_{\mathrm{HED}} = (\mathcal{N}, \Sigma_{\mathrm{tok}}, P, S)$ with nonterminals $\mathcal{N} = \{S, E, E', I\}$, start symbol $S$, and productions $P$:

$$
S \to I\,E', \qquad E \to I\,E', \qquad E' \to \mathtt{,}\,I\,E' \mid \varepsilon, \qquad I \to \mathsf{TAG} \mid \mathtt{(}\,E\,\mathtt{)}.
$$

The corresponding **abstract HED syntax trees** distinguish two sorts:

1. an **item** $i \in \mathcal{I}_{\mathrm{HED}}$ is either an atomic tag $\mathrm{Atom}(\tau)$ or a **parenthesized tag group** $\mathrm{Group}(c_1, \dots, c_m)$ ($m \ge 1$, $c_r \in \mathcal{I}_{\mathrm{HED}}$) produced by `(` $E$ `)`;

2. a **top-level event annotation** $e \in \mathcal{T}_{\mathrm{HED}}$ has the form $\mathrm{Event}(i_1, \dots, i_k)$ ($k \ge 1$, $i_r \in \mathcal{I}_{\mathrm{HED}}$) produced by the start symbol $S$.

Empty strings, empty parentheses `()`, leading or trailing commas, and consecutive commas `,,` are excluded by $G_{\mathrm{HED}}$ (matching HED Specification v3.3.0, Section 3.2.7.3).

## Depends on

- [Formal Hierarchical Event Descriptor (HED) taxonomy schema](hed-taxonomy-schema-dag.md)

## Proof depends on

- [Formal Hierarchical Event Descriptor (HED) taxonomy schema](hed-taxonomy-schema-dag.md)

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Section 2.3, [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Sections 3.2.7.1 (Parenthesis and order) and 3.2.7.3 (Empty tags and groups), [03_HED_formats.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md).

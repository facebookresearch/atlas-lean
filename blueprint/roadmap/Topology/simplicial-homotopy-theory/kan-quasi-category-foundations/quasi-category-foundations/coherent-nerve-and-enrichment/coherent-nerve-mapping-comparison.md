# Coherent nerve preserves derived mapping spaces

For a locally Kan simplicial category $\mathcal C$ and objects $x,y$, the counit

\[
\mathfrak C[N_{\mathrm{hc}}(\mathcal C)](x,y)\longrightarrow\mathcal C(x,y)
\]

is a weak homotopy equivalence, where $\mathfrak C$ is coherent realization.
Consequently $\operatorname{Map}_{N_{\mathrm{hc}}(\mathcal C)}(x,y)\simeq\mathcal C(x,y)$,
and the homotopy category of $N_{\mathrm{hc}}(\mathcal C)$ is equivalent to the category
with objects those of $\mathcal C$ and morphisms $\pi_0\mathcal C(x,y)$.

## Proof sketch

Straighten the representable right slice and compare it with the coherent-realization
representable and the right mapping-space fiber. These comparisons identify the
counit mapping space with the original Kan mapping object. The edge-class homotopy
category comparison then identifies its morphisms with these components.

## Depends on

- [Simplicial category](simplicial-category.md)
- [The homotopy category of a simplicial set](../quasi-categories-and-functors/homotopy-category.md)
- [Homotopy-coherent nerve](homotopy-coherent-nerve.md)
- [Homotopy-coherent realization of a simplicial set](coherent-realization.md)
- [Mapping Space](../../../../not-yet-classified/stable-infinity-mapping-spaces/mapping-space.md)

## Proof depends on

- [Space-valued straightening is a Quillen equivalence](../model-structures-and-fibrations/unmarked-straightening-quillen-equivalence.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem 2.2.0.1, proof route stated there and §2.2.4.

## Expansion

Supply the quasi-category edge-class/composition comparison of HTT Propositions 1.2.3.5–1.2.3.9, identifying its homotopy category with the component category of coherent realization. The path/triangle homotopy-category constructor does not itself establish this comparison. Retain the existing straightening proof route; a Bergner–Joyal equivalence that depends on this mapping comparison cannot be its earlier proof input.

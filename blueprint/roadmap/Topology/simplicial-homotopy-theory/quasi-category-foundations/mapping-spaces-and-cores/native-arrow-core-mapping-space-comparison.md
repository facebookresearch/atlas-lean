# The native arrow-core fibre computes the derived mapping space

For a quasi-category C and vertices x,y, the native simplicial pullback core(C^Δ[1])
×_{core(C^Δ[0])×core(C^Δ[0])} core(Δ[0]), formed from the fixed endpoints, is naturally
equivalent to the Kan mapping fibre of C^Δ[1] → C×C at (x,y), and hence to Map_C(x,y).

## Proof sketch

Identify C^Δ[0] with C and core(Δ[0]) with the terminal simplicial set. The
inverse-witness comparison identifies the native core with the maximal core. Since core
is a right adjoint, it preserves the relevant pullback; the fixed-endpoint fibre is
already Kan and equals its own core, giving the comparison.

## Depends on

- [Mapping Space](../../../not-yet-classified/stable-infinity-mapping-spaces/mapping-space.md)
- [Quasi-categories and inner horn fillers](../../quasi-category.md)
- [Fixed-endpoint arrow fibres are Kan mapping spaces](arrow-mapping-fibre-is-kan.md)
- [The maximal core is right adjoint to groupoid inclusion](core-right-adjoint.md)

## Proof depends on

- [Equivalence edges are exactly edges with inverse simplices](equivalence-edge-inverse-witness-comparison.md)

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [checked edition](https://emilyriehl.github.io/files/elements.pdf), Definition 3.2.1, Proposition 3.4.10 and Lemma 12.1.12.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition 1.2.2.1 and §1.2.2 mapping-space models.

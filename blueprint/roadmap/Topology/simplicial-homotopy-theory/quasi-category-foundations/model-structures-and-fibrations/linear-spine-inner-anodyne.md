# The linear simplex spine is inner anodyne

The union of consecutive edges0→1→…→n inΔⁿ includes intoΔⁿ by a composite of pushouts of inner-horn inclusions.

## Proof sketch

Inductively first fill the spine on vertices0,…,n−1. Starting withΔ^(n−1) and the edge(n−1,n), attach I∪{n−1,n} for every nonempty I⊂{0,…,n−2}, ordered by cardinality, using the inner horn missing vertex n−1. All other faces are earlier attachments or lie inΔ^(n−1); the new missing face is I∪{n}. This fills exactlyΔⁿ. The same countable union of these finite filtrations gives the nerve of the linear nonnegative-integer category.

## Depends on

## Proof depends on

- [Inner anodyne maps are stable under pushout products with monomorphisms](inner-anodyne-pushout-product.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §2.1.2, inner-horn/inner-anodyne calculus; the explicit elementary filtration is given here.

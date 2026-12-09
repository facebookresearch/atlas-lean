# Multicolor triangle Ramsey numbers

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)
- [Explicit lower bound for the multicolor triangle Ramsey number](multicolor-triangle-ramsey-number-explic.md)

- [Superexponential growth of multicolor triangle Ramsey numbers](superexponential-growth-of-multicolor-triangle-ramsey-numbers.md)
- [Logarithmic coefficients for multicolor triangle Ramsey numbers](logarithmic-coefficients-for-multicolor-triangle-ramsey-numbers.md)
- [Theta growth of the logarithmic multicolor triangle Ramsey number](theta-growth-of-the-logarithmic-ramsey-number.md)

## Recursive palette stages

The following is a claim of the `openai/ten-proofs` multicolor-triangle-Ramsey development at revision `94bc0feb`. No public comparator or kernel check for this statement is cited here.

For natural numbers $H,a\ge2$ and $0\le r\le H$, the source [states](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2044-L2052) that there are an order $n$ and a complete-graph edge coloring on $n$ vertices with $ras$ available colors, where $w=\lceil 2H\log H\rceil$ and $s=w(w+1)+1$. In the same witness, every color graph is triangle-free and $(r+1)$-colorable, and $n$ satisfies the stage order bound. At $r=H$ this gives the color count $Has$; the standard width is $a=\max(2,\lceil\log H\rceil)$.

The development [claims a saturated matrix at these dimensions](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1858-L1867) and [constructs its candidate covering maps](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1922-L1930). Its [single-step claim](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1969-L1988) takes an $s$-separated family $\mathcal F$ of $t$-subsets of $[N]$ and an old coloring on $n$ vertices with $N-t$ colors. If every old color graph is triangle-free and $j$-colorable, with $j\le H$, the claimed new coloring has $|\mathcal F|n$ vertices and $N$ available colors. Each new color graph is claimed to be triangle-free and $(j+1)$-colorable. The source's [block certificate](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1469-L1494) specifies the local conditions behind both invariants.

- [Alphabet matrix saturation](alphabet-matrix-saturation.md)
- [Separated palette families](separated-palette-families.md)
- [Coordinate-covering pairs](coordinate-covering-pairs.md)
- [Coordinate guesses from a saturated matrix](coordinate-guesses-from-a-saturated-matrix.md)
- [Palette stage parameters](palette-stage-parameters.md)
- [Edge coloring for one palette stage](palette-stage-edge-coloring.md)
- [Palette block certificates and disjoint color classes](palette-block-certificates.md)
- [Global vertex labels for a stage color](global-labels-for-a-stage-color.md)
- [Triangle-freeness of a stage coloring](triangle-freeness-of-a-stage-coloring.md)
- [Order invariant for a palette stage](palette-stage-order-bound.md)

## Ramsey lower bounds
- [Ramsey lower bound from a recursive palette construction](recursive-palette-ramsey-lower-bound.md)
- [All-color Ramsey lower bound from palette stages](all-color-ramsey-lower-bound-at-palette-stages.md)

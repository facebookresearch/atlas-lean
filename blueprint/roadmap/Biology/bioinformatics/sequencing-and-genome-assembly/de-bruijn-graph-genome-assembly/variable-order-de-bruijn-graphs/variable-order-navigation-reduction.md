# Variable Order navigation reduction

Variable-order navigation in a padded BOSS de Bruijn matrix reduces to maximum-order
navigation and suffix truncation. All orders share maximal intervals of the same rows, and
`n` maximum-order nodes occupy at most `σ * n` rows. Here `σ` counts ordinary symbols only;
the alphabet additionally contains its least sentinel. The ordinary alphabet is nonempty:
a singleton terminal node would otherwise violate the row bound when `σ = 0`.

Rows are distinct length-`K + 1` words, sorted co-lexicographically by their sources with
final-symbol ties. `SentinelPadding` records incoming support for ordinary sources, outgoing
support for sentinel-free targets, and complete start-dummy chains anchored at represented
ordinary sources. Those chains supply incoming support to their intermediate sources and
connect their targets to the next source; the all-sentinel start source needs no incoming
row. Terminal dummies are singleton source blocks and need no row starting at their target.
Their sentinel labels never represent edges, but their rows remain in intervals and counts.

`choose` selects any member of a nonempty candidate set and returns `none` exactly for an
empty set. Absent edges propagate `none`. Backward navigation takes finite unions and images
to remove duplicates. The last-character identity requires positive order; forward and
backward also cover order zero. Maximum-order nodes use the primitives directly.

## Sources

- C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, "Variable-order de Bruijn graphs" (2014), Sections 3–4, https://doi.org/10.48550/arXiv.1411.2718.

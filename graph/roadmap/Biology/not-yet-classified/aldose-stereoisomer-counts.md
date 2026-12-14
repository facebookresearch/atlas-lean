# Aldose Stereoisomer Count Wanted

The open-chain aldoses with `k + 3` carbons, for `k : Fin 4`, are the aldotrioses,
aldotetroses, aldopentoses, and aldohexoses. In a standard Fischer projection, carbon
positions are indexed from zero, with the aldehyde at the top and the terminal `CH₂OH` at
the bottom. The chirality centres are exactly the internal carbons. A stereoisomer is
specified by the side of each internal hydroxyl group (`true` for right, `false` for left;
hydrogen is on the other side). At the centre farthest from the aldehyde, right is the R
configuration of D-glyceraldehyde, making the sugar D; left makes it L. A D,L pair has D
first and L second, with opposite configurations at every centre.

There are `k + 1` chirality centres, `2 ^ (k + 1)` stereoisomers, and `2 ^ k` D,L pairs,
giving respectively `(1, 2, 1)`, `(2, 4, 2)`, `(3, 8, 4)`, and `(4, 16, 8)`. Each D sugar
and each L sugar has exactly one partner in these pairs. Ketoses and cyclic forms are
excluded.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3, “D, L Sugars”, https://openstax.org/books/organic-chemistry/pages/25-3-d-l-sugars, and §25.4, “Configurations of the Aldoses”, Fig. 25.4 and the Fischer projection construction, https://openstax.org/books/organic-chemistry/pages/25-4-configurations-of-the-aldoses.

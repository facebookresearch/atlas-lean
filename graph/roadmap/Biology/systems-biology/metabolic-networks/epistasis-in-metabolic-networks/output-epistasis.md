# Output Epistasis

The epistasis at the output `g` of two mutations with relative effects `d.1`, `d.2` on the input
`y` and input epistasis `ε`. The joint input effect is then `d.1 + d.2 + 2 * ε * d.1 * d.2`, and the
value is `epistasis` of `relativeEffect g y d.1`, `relativeEffect g y d.2` and
`relativeEffect g y (d.1 + d.2 + 2 * ε * d.1 * d.2)`.

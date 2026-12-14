# Exchanged Heat Matrix

The exchanged heat matrix `E = F D_h`, where `F = G.insulatedHeatDiffusionMatrix β` is the
insulated heat diffusion matrix of the interaction graph `G` with parameter `β`, and
`D_h = Matrix.diagonal h` is the diagonal matrix of the gene scores `h`; entrywise,
`E i j = F i j * h j`.

## Sources

- Leiserson et al., *Nature Genetics* 47 (2015), Online Methods, "Exchanged heat matrix", https://doi.org/10.1038/ng.3168.

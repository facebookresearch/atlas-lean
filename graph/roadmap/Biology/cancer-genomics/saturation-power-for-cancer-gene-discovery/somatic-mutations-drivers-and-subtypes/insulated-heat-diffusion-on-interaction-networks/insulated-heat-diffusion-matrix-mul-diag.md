# Exchanged heat is the heat at equilibrium of a scaled heat source

Let `G` be a finite
simple graph with no isolated vertices (`0 < deg v` for every `v`), let `W i j = 1 / deg j` for
adjacent `i` and `j` and `W i j = 0` otherwise, let `0 < β ≤ 1`, let
`F = β (I - (1 - β) W)⁻¹`, and let `h` be a real vector. The exchanged heat matrix `E = F D_h`,
where `D_h` is the diagonal matrix of `h`, has entries `E i j = F i j * h j`. For every `j`, its
column `(E i j)ᵢ` is the heat at equilibrium when heat `h j` is placed on `j`: the unique vector
`x` with `x = β h_j e_j + (1 - β) W x`, in which each vertex `k` passes the fraction `1 - β` of
its heat `x k` to its neighbours in equal shares.

## Sources

- M. D. M. Leiserson, F. Vandin, H.-T. Wu, J. R. Dobson, J. V. Eldridge, et al., "Pan-cancer network analysis identifies combinations of rare somatic mutations across pathways and protein complexes", *Nature Genetics* 47(2) (2015), 106–114, Online Methods, "HotNet2", paragraph "Exchanged heat matrix" (`E = F D_h`, and `E(i, j) = F(i, j) h(j)` is the amount of heat that diffuses from `j` to `i` when heat `h(j)` is placed on `j`), with the equilibrium of the insulated heat diffusion process from the paragraph "Heat Diffusion". https://doi.org/10.1038/ng.3168

# Last-edge recursion for total weights

For a model `M` whose type graph is acyclic, and
every vertex `y` other than the root,

$$\varphi_y = \sum_{x \to y} \Phi_x\, \nu(x, y),$$

the sum over the parents `x` of `y` in the type graph, with `Φ_1 = 1` at the root and
`Φ_x = φ_x / (λ - λ(x))` at every other vertex.

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General framework, equations (2)–(3), and Materials and methods (`φ_x`, `Φ_x`).

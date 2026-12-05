# Target weight under changed seeding rates

For a model `M` whose type graph is acyclic
and whose root is not the target, and for seeding rates `s`, the total target weight of
`M.withSeeding s` (target seeding rates `ν(x, N) = s(x)`) is

$$\varphi_N = \sum_{x \to N} \Phi_x\, s(x),$$

the sum over the parents `x` of the target, with the growth amplitudes `Φ_x` of `M`.

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, equations (2)–(3), Materials and methods (`Φ_x`, and the immigration rate `Z_x(t) ν(x, N)` into the target).

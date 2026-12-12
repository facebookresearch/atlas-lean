# Discrete Pontryagin conditions for regional vaccination

Let `A > 0` and let `u` be an
admissible vaccination sequence minimizing the cost of region `j`, the other regions' infectives
entering as the given sequence `e`. Then there are costates `ζ i = (ζ₁, ζ₂, ζ₃)` with
`ζ T = (0, αI, -αR)`, such that for every `i < T`:
* `ζ i` is the partial derivative of the Hamiltonian at time `i` (with costates `ζ (i + 1)`) in
  `S`, `I` and `R`, at the optimal state;
* `u i` minimizes that Hamiltonian over `[uMin, uMax]`;
* `u i = min (max uMin ((ζ₁ - ζ₃) S / A)) uMax` with the costates `ζ (i + 1)`.

## Sources

- O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930, Theorem 3.2.2, Equations (8)–(12), doi:10.1007/s40435-016-0233-2.

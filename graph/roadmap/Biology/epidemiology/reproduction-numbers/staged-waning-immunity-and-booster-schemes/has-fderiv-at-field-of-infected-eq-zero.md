# Jacobian at an infection-free state

At every state `E` with prevalence `E (.inl ()) = 0`,
the vector field `field n P` has Fréchet derivative the block matrix
`fromBlocks (F - V) 0 C (suscMatrix n P)` (rows and columns ordered as `Unit ⊕ Fin (n + 1)`), where
`F` and `V` are the `1 × 1` matrices `(∑ j, β j * E (.inr j))` and `(r + μ)`, and the column `C` has
entry `c_i - β i * E (.inr i)` at stage `i`, with `c_i = r` if `i = 0` and `0` otherwise. This is
the block lower-triangular form of van den Driessche and Watmough, with `I` the only infected
compartment.

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, the Jacobian (3.12) at the disease-free equilibrium; P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48, Lemma 1.

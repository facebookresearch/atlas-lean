# The Dirac-delta form of admixture

**The Dirac-delta form of admixture** (Gutenkunst, Hernandez, Williamson and Bustamante
2009, Equation 2). Let `ν` be a measure on the frequency vectors of `P` populations, `ρ` a
measurable density with respect to `ν`, `i` and `j` populations, `f` a real number and `g` a
measurable function from the frequency vectors of `P + 1` populations to `[0, ∞]`. Then
`∫ g d(admix i j f (ρ ν)) = ∫ ρ(x) g(x, f x_i + (1 - f) x_j) dν(x)`: the admixed measure acts
on `g` as `ρ(x) δ(x_{P+1} - [f x_i + (1 - f) x_j])` does.

# Admixture

**Admixture** (Gutenkunst, Hernandez, Williamson and Bustamante 2009, Equation 2). A new
population `P + 1` formed from populations `i` and `j` in proportions `f` and `1 - f`
(`0 ≤ f ≤ 1` in the model) has frequency `f x_i + (1 - f) x_j`. On a measure `μ` of derived
mutations over the frequency vectors of `P` populations, admixture is the image of `μ` under
`x ↦ (x, f x_i + (1 - f) x_j)`, the new population being the last coordinate. When `μ` has
density `φ`, this is the measure that Equation 2 writes `φ(x) δ(x_{P+1} - [f x_i + (1 - f) x_j])`
(`lintegral_admix_withDensity`). For `0 ≤ f ≤ 1` it carries a measure on `[0, 1]^P` to a measure
on `[0, 1]^{P+1}` (`admix_compl_Icc`).

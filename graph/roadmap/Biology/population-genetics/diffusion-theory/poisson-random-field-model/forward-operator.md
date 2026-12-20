# Forward operator of the multi-population diffusion

**Forward operator of the multi-population diffusion** (Gutenkunst, Hernandez, Williamson and
Bustamante 2009, Equation 1). For `P` populations with relative effective sizes `ν i`, scaled
selection coefficients `γ i` and scaled migration rates `M i j = M_{i←j}` (into population `i`
from population `j`), and a density `φ` on frequency vectors `x : Fin P → ℝ`, it is
`½ ∑_i ∂²/∂x_i² [x_i (1 - x_i) / ν_i · φ](x) - ∑_i ∂/∂x_i [(γ_i x_i (1 - x_i)`
`+ ∑_j M_{i←j} (x_j - x_i)) φ](x)`, with the coordinate partial derivatives
`MetaMathlibExt.partialDeriv`; in the source's words, the first sum models genetic drift and the
second selection and migration. The model has `ν i > 0` and `M i j ≥ 0`. Lean's `a / 0 = 0`
gives the drift coefficient `0` when `ν i = 0`, and a partial derivative is `0` where the
function is not differentiable along its axis.
